import ImbalancedChen.P2OriginalCompactForestUpperAssembly
import ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128
import Mathlib.Tactic.FinCases

/-! Actual root 7 / R, bits [11189,11444), leaves [5598,5726).
The same 128 accepted numerical bounds are grouped into real subtrees
of at most 16 leaves. Private proofs have independent local contexts.
Only original source children, width guards, and integer sums are checked.
No leaf enclosure is recomputed. The public endpoint is unchanged. -/
namespace ImbalancedChen.P2OriginalCompactForestSubtree0128

open P2OriginalCompactQ80EncloserSourceOnly
open P2OriginalAdaptiveSourceSplitSourceOnly
open P2OriginalPriorityForestLedgerSourceOnly
open P2OriginalCompactForestUpperAssembly

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] enclose

private theorem chunk0002 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 24159191040], ![159383552000, 159383552000, 26172456960]),
      upperSum (treeEntries tree) ≤ 56836360533877714 := by
  let c0002 : RawBox := (![157286400000, 157286400000, 24159191040], ![159383552000, 159383552000, 26172456960])
  let c0003 : RawBox := (![157286400000, 157286400000, 24159191040], ![159383552000, 159383552000, 25165824000])
  let c0004 : RawBox := (![157286400000, 157286400000, 24159191040], ![159383552000, 159383552000, 24662507520])
  let c0005 : RawBox := (![157286400000, 157286400000, 24662507520], ![159383552000, 159383552000, 25165824000])
  let c0006 : RawBox := (![157286400000, 157286400000, 24662507520], ![159383552000, 159383552000, 24914165760])
  let c0007 : RawBox := (![157286400000, 157286400000, 24914165760], ![159383552000, 159383552000, 25165824000])
  let c0008 : RawBox := (![157286400000, 157286400000, 25165824000], ![159383552000, 159383552000, 26172456960])
  let c0009 : RawBox := (![157286400000, 157286400000, 25165824000], ![159383552000, 159383552000, 25669140480])
  let c0010 : RawBox := (![157286400000, 157286400000, 25165824000], ![159383552000, 159383552000, 25417482240])
  let c0011 : RawBox := (![157286400000, 157286400000, 25417482240], ![159383552000, 159383552000, 25669140480])
  let c0012 : RawBox := (![157286400000, 157286400000, 25669140480], ![159383552000, 159383552000, 26172456960])
  let c0013 : RawBox := (![157286400000, 157286400000, 25669140480], ![159383552000, 159383552000, 25920798720])
  let c0014 : RawBox := (![157286400000, 157286400000, 25920798720], ![159383552000, 159383552000, 26172456960])
  have hNode0004 : ∃ tree : SourceTree enclose c0004,
      upperSum (treeEntries tree) ≤ 9880750166938885 := by
    have hi : 0 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[0]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0004 9880750166938885 hrow
  have hNode0006 : ∃ tree : SourceTree enclose c0006,
      upperSum (treeEntries tree) ≤ 5401974273534642 := by
    have hi : 1 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[1]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0006 5401974273534642 hrow
  have hNode0007 : ∃ tree : SourceTree enclose c0007,
      upperSum (treeEntries tree) ≤ 6240408946029752 := by
    have hi : 2 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[2]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0007 6240408946029752 hrow
  have hNode0005 : ∃ tree : SourceTree enclose c0005,
      upperSum (treeEntries tree) ≤ 11642383219564394 := by
    have hLeft : sourceLeft c0005 = c0006 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0005 = c0007 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (5401974273534642 : ℤ) + 6240408946029752 = 11642383219564394 by decide] using
      (split_upper (enclose := enclose) c0005 (by decide) 5401974273534642 6240408946029752
        (by rw [hLeft]; exact hNode0006)
        (by rw [hRight]; exact hNode0007))
  have hNode0003 : ∃ tree : SourceTree enclose c0003,
      upperSum (treeEntries tree) ≤ 21523133386503279 := by
    have hLeft : sourceLeft c0003 = c0004 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0003 = c0005 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9880750166938885 : ℤ) + 11642383219564394 = 21523133386503279 by decide] using
      (split_upper (enclose := enclose) c0003 (by decide) 9880750166938885 11642383219564394
        (by rw [hLeft]; exact hNode0004)
        (by rw [hRight]; exact hNode0005))
  have hNode0010 : ∃ tree : SourceTree enclose c0010,
      upperSum (treeEntries tree) ≤ 7172946864408563 := by
    have hi : 3 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[3]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0010 7172946864408563 hrow
  have hNode0011 : ∃ tree : SourceTree enclose c0011,
      upperSum (treeEntries tree) ≤ 8205236632001532 := by
    have hi : 4 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[4]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0011 8205236632001532 hrow
  have hNode0009 : ∃ tree : SourceTree enclose c0009,
      upperSum (treeEntries tree) ≤ 15378183496410095 := by
    have hLeft : sourceLeft c0009 = c0010 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0009 = c0011 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (7172946864408563 : ℤ) + 8205236632001532 = 15378183496410095 by decide] using
      (split_upper (enclose := enclose) c0009 (by decide) 7172946864408563 8205236632001532
        (by rw [hLeft]; exact hNode0010)
        (by rw [hRight]; exact hNode0011))
  have hNode0013 : ∃ tree : SourceTree enclose c0013,
      upperSum (treeEntries tree) ≤ 9342998762352767 := by
    have hi : 5 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[5]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0013 9342998762352767 hrow
  have hNode0014 : ∃ tree : SourceTree enclose c0014,
      upperSum (treeEntries tree) ≤ 10592044888611573 := by
    have hi : 6 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[6]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0014 10592044888611573 hrow
  have hNode0012 : ∃ tree : SourceTree enclose c0012,
      upperSum (treeEntries tree) ≤ 19935043650964340 := by
    have hLeft : sourceLeft c0012 = c0013 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0012 = c0014 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9342998762352767 : ℤ) + 10592044888611573 = 19935043650964340 by decide] using
      (split_upper (enclose := enclose) c0012 (by decide) 9342998762352767 10592044888611573
        (by rw [hLeft]; exact hNode0013)
        (by rw [hRight]; exact hNode0014))
  have hNode0008 : ∃ tree : SourceTree enclose c0008,
      upperSum (treeEntries tree) ≤ 35313227147374435 := by
    have hLeft : sourceLeft c0008 = c0009 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0008 = c0012 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (15378183496410095 : ℤ) + 19935043650964340 = 35313227147374435 by decide] using
      (split_upper (enclose := enclose) c0008 (by decide) 15378183496410095 19935043650964340
        (by rw [hLeft]; exact hNode0009)
        (by rw [hRight]; exact hNode0012))
  have hNode0002 : ∃ tree : SourceTree enclose c0002,
      upperSum (treeEntries tree) ≤ 56836360533877714 := by
    have hLeft : sourceLeft c0002 = c0003 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0002 = c0008 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (21523133386503279 : ℤ) + 35313227147374435 = 56836360533877714 by decide] using
      (split_upper (enclose := enclose) c0002 (by decide) 21523133386503279 35313227147374435
        (by rw [hLeft]; exact hNode0003)
        (by rw [hRight]; exact hNode0008))
  exact hNode0002

private theorem chunk0016 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 26172456960], ![159383552000, 159383552000, 27179089920]),
      upperSum (treeEntries tree) ≤ 73598934761427453 := by
  let c0016 : RawBox := (![157286400000, 157286400000, 26172456960], ![159383552000, 159383552000, 27179089920])
  let c0017 : RawBox := (![157286400000, 157286400000, 26172456960], ![159383552000, 159383552000, 26675773440])
  let c0018 : RawBox := (![157286400000, 157286400000, 26172456960], ![159383552000, 159383552000, 26424115200])
  let c0019 : RawBox := (![157286400000, 157286400000, 26424115200], ![159383552000, 159383552000, 26675773440])
  let c0020 : RawBox := (![157286400000, 157286400000, 26424115200], ![158334976000, 159383552000, 26675773440])
  let c0021 : RawBox := (![158334976000, 157286400000, 26424115200], ![159383552000, 159383552000, 26675773440])
  let c0022 : RawBox := (![158334976000, 157286400000, 26424115200], ![159383552000, 158334976000, 26675773440])
  let c0023 : RawBox := (![158334976000, 158334976000, 26424115200], ![159383552000, 159383552000, 26675773440])
  let c0024 : RawBox := (![157286400000, 157286400000, 26675773440], ![159383552000, 159383552000, 27179089920])
  let c0025 : RawBox := (![157286400000, 157286400000, 26675773440], ![159383552000, 159383552000, 26927431680])
  let c0026 : RawBox := (![157286400000, 157286400000, 26675773440], ![158334976000, 159383552000, 26927431680])
  let c0027 : RawBox := (![158334976000, 157286400000, 26675773440], ![159383552000, 159383552000, 26927431680])
  let c0028 : RawBox := (![158334976000, 157286400000, 26675773440], ![159383552000, 158334976000, 26927431680])
  let c0029 : RawBox := (![158334976000, 158334976000, 26675773440], ![159383552000, 159383552000, 26927431680])
  let c0030 : RawBox := (![157286400000, 157286400000, 26927431680], ![159383552000, 159383552000, 27179089920])
  let c0031 : RawBox := (![157286400000, 157286400000, 26927431680], ![158334976000, 159383552000, 27179089920])
  let c0032 : RawBox := (![158334976000, 157286400000, 26927431680], ![159383552000, 159383552000, 27179089920])
  let c0033 : RawBox := (![158334976000, 157286400000, 26927431680], ![159383552000, 158334976000, 27179089920])
  let c0034 : RawBox := (![158334976000, 158334976000, 26927431680], ![159383552000, 159383552000, 27179089920])
  have hNode0018 : ∃ tree : SourceTree enclose c0018,
      upperSum (treeEntries tree) ≤ 11958295385075126 := by
    have hi : 7 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[7]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0018 11958295385075126 hrow
  have hNode0020 : ∃ tree : SourceTree enclose c0020,
      upperSum (treeEntries tree) ≤ 8558988649991651 := by
    have hi : 8 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[8]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0020 8558988649991651 hrow
  have hNode0022 : ∃ tree : SourceTree enclose c0022,
      upperSum (treeEntries tree) ≤ 6023238590834843 := by
    have hi : 9 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[9]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0022 6023238590834843 hrow
  have hNode0023 : ∃ tree : SourceTree enclose c0023,
      upperSum (treeEntries tree) ≤ 3637824254781202 := by
    have hi : 10 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[10]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0023 3637824254781202 hrow
  have hNode0021 : ∃ tree : SourceTree enclose c0021,
      upperSum (treeEntries tree) ≤ 9661062845616045 := by
    have hLeft : sourceLeft c0021 = c0022 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0021 = c0023 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6023238590834843 : ℤ) + 3637824254781202 = 9661062845616045 by decide] using
      (split_upper (enclose := enclose) c0021 (by decide) 6023238590834843 3637824254781202
        (by rw [hLeft]; exact hNode0022)
        (by rw [hRight]; exact hNode0023))
  have hNode0019 : ∃ tree : SourceTree enclose c0019,
      upperSum (treeEntries tree) ≤ 18220051495607696 := by
    have hLeft : sourceLeft c0019 = c0020 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0019 = c0021 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (8558988649991651 : ℤ) + 9661062845616045 = 18220051495607696 by decide] using
      (split_upper (enclose := enclose) c0019 (by decide) 8558988649991651 9661062845616045
        (by rw [hLeft]; exact hNode0020)
        (by rw [hRight]; exact hNode0021))
  have hNode0017 : ∃ tree : SourceTree enclose c0017,
      upperSum (treeEntries tree) ≤ 30178346880682822 := by
    have hLeft : sourceLeft c0017 = c0018 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0017 = c0019 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (11958295385075126 : ℤ) + 18220051495607696 = 30178346880682822 by decide] using
      (split_upper (enclose := enclose) c0017 (by decide) 11958295385075126 18220051495607696
        (by rw [hLeft]; exact hNode0018)
        (by rw [hRight]; exact hNode0019))
  have hNode0026 : ∃ tree : SourceTree enclose c0026,
      upperSum (treeEntries tree) ≤ 9624684654084489 := by
    have hi : 11 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[11]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0026 9624684654084489 hrow
  have hNode0028 : ∃ tree : SourceTree enclose c0028,
      upperSum (treeEntries tree) ≤ 6773077864716535 := by
    have hi : 12 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[12]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0028 6773077864716535 hrow
  have hNode0029 : ∃ tree : SourceTree enclose c0029,
      upperSum (treeEntries tree) ≤ 4083528741644546 := by
    have hi : 13 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[13]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0029 4083528741644546 hrow
  have hNode0027 : ∃ tree : SourceTree enclose c0027,
      upperSum (treeEntries tree) ≤ 10856606606361081 := by
    have hLeft : sourceLeft c0027 = c0028 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0027 = c0029 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6773077864716535 : ℤ) + 4083528741644546 = 10856606606361081 by decide] using
      (split_upper (enclose := enclose) c0027 (by decide) 6773077864716535 4083528741644546
        (by rw [hLeft]; exact hNode0028)
        (by rw [hRight]; exact hNode0029))
  have hNode0025 : ∃ tree : SourceTree enclose c0025,
      upperSum (treeEntries tree) ≤ 20481291260445570 := by
    have hLeft : sourceLeft c0025 = c0026 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0025 = c0027 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9624684654084489 : ℤ) + 10856606606361081 = 20481291260445570 by decide] using
      (split_upper (enclose := enclose) c0025 (by decide) 9624684654084489 10856606606361081
        (by rw [hLeft]; exact hNode0026)
        (by rw [hRight]; exact hNode0027))
  have hNode0031 : ∃ tree : SourceTree enclose c0031,
      upperSum (treeEntries tree) ≤ 10783375107072916 := by
    have hi : 14 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[14]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0031 10783375107072916 hrow
  have hNode0033 : ∃ tree : SourceTree enclose c0033,
      upperSum (treeEntries tree) ≤ 7588426240678022 := by
    have hi : 15 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[15]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0033 7588426240678022 hrow
  have hNode0034 : ∃ tree : SourceTree enclose c0034,
      upperSum (treeEntries tree) ≤ 4567495272548123 := by
    have hi : 16 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[16]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0034 4567495272548123 hrow
  have hNode0032 : ∃ tree : SourceTree enclose c0032,
      upperSum (treeEntries tree) ≤ 12155921513226145 := by
    have hLeft : sourceLeft c0032 = c0033 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0032 = c0034 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (7588426240678022 : ℤ) + 4567495272548123 = 12155921513226145 by decide] using
      (split_upper (enclose := enclose) c0032 (by decide) 7588426240678022 4567495272548123
        (by rw [hLeft]; exact hNode0033)
        (by rw [hRight]; exact hNode0034))
  have hNode0030 : ∃ tree : SourceTree enclose c0030,
      upperSum (treeEntries tree) ≤ 22939296620299061 := by
    have hLeft : sourceLeft c0030 = c0031 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0030 = c0032 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (10783375107072916 : ℤ) + 12155921513226145 = 22939296620299061 by decide] using
      (split_upper (enclose := enclose) c0030 (by decide) 10783375107072916 12155921513226145
        (by rw [hLeft]; exact hNode0031)
        (by rw [hRight]; exact hNode0032))
  have hNode0024 : ∃ tree : SourceTree enclose c0024,
      upperSum (treeEntries tree) ≤ 43420587880744631 := by
    have hLeft : sourceLeft c0024 = c0025 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0024 = c0030 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (20481291260445570 : ℤ) + 22939296620299061 = 43420587880744631 by decide] using
      (split_upper (enclose := enclose) c0024 (by decide) 20481291260445570 22939296620299061
        (by rw [hLeft]; exact hNode0025)
        (by rw [hRight]; exact hNode0030))
  have hNode0016 : ∃ tree : SourceTree enclose c0016,
      upperSum (treeEntries tree) ≤ 73598934761427453 := by
    have hLeft : sourceLeft c0016 = c0017 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0016 = c0024 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (30178346880682822 : ℤ) + 43420587880744631 = 73598934761427453 by decide] using
      (split_upper (enclose := enclose) c0016 (by decide) 30178346880682822 43420587880744631
        (by rw [hLeft]; exact hNode0017)
        (by rw [hRight]; exact hNode0024))
  exact hNode0016

private theorem chunk0035 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 27179089920], ![159383552000, 159383552000, 28185722880]),
      upperSum (treeEntries tree) ≤ 101645669230011204 := by
  let c0035 : RawBox := (![157286400000, 157286400000, 27179089920], ![159383552000, 159383552000, 28185722880])
  let c0036 : RawBox := (![157286400000, 157286400000, 27179089920], ![159383552000, 159383552000, 27682406400])
  let c0037 : RawBox := (![157286400000, 157286400000, 27179089920], ![159383552000, 159383552000, 27430748160])
  let c0038 : RawBox := (![157286400000, 157286400000, 27179089920], ![158334976000, 159383552000, 27430748160])
  let c0039 : RawBox := (![157286400000, 157286400000, 27179089920], ![158334976000, 158334976000, 27430748160])
  let c0040 : RawBox := (![157286400000, 158334976000, 27179089920], ![158334976000, 159383552000, 27430748160])
  let c0041 : RawBox := (![158334976000, 157286400000, 27179089920], ![159383552000, 159383552000, 27430748160])
  let c0042 : RawBox := (![158334976000, 157286400000, 27179089920], ![159383552000, 158334976000, 27430748160])
  let c0043 : RawBox := (![158334976000, 158334976000, 27179089920], ![159383552000, 159383552000, 27430748160])
  let c0044 : RawBox := (![157286400000, 157286400000, 27430748160], ![159383552000, 159383552000, 27682406400])
  let c0045 : RawBox := (![157286400000, 157286400000, 27430748160], ![158334976000, 159383552000, 27682406400])
  let c0046 : RawBox := (![157286400000, 157286400000, 27430748160], ![158334976000, 158334976000, 27682406400])
  let c0047 : RawBox := (![157286400000, 158334976000, 27430748160], ![158334976000, 159383552000, 27682406400])
  let c0048 : RawBox := (![158334976000, 157286400000, 27430748160], ![159383552000, 159383552000, 27682406400])
  let c0049 : RawBox := (![158334976000, 157286400000, 27430748160], ![159383552000, 158334976000, 27682406400])
  let c0050 : RawBox := (![158334976000, 158334976000, 27430748160], ![159383552000, 159383552000, 27682406400])
  let c0051 : RawBox := (![157286400000, 157286400000, 27682406400], ![159383552000, 159383552000, 28185722880])
  let c0052 : RawBox := (![157286400000, 157286400000, 27682406400], ![159383552000, 159383552000, 27934064640])
  let c0053 : RawBox := (![157286400000, 157286400000, 27682406400], ![158334976000, 159383552000, 27934064640])
  let c0054 : RawBox := (![157286400000, 157286400000, 27682406400], ![158334976000, 158334976000, 27934064640])
  let c0055 : RawBox := (![157286400000, 158334976000, 27682406400], ![158334976000, 159383552000, 27934064640])
  let c0056 : RawBox := (![158334976000, 157286400000, 27682406400], ![159383552000, 159383552000, 27934064640])
  let c0057 : RawBox := (![158334976000, 157286400000, 27682406400], ![159383552000, 158334976000, 27934064640])
  let c0058 : RawBox := (![158334976000, 158334976000, 27682406400], ![159383552000, 159383552000, 27934064640])
  let c0059 : RawBox := (![157286400000, 157286400000, 27934064640], ![159383552000, 159383552000, 28185722880])
  let c0060 : RawBox := (![157286400000, 157286400000, 27934064640], ![158334976000, 159383552000, 28185722880])
  let c0061 : RawBox := (![157286400000, 157286400000, 27934064640], ![158334976000, 158334976000, 28185722880])
  let c0062 : RawBox := (![157286400000, 158334976000, 27934064640], ![158334976000, 159383552000, 28185722880])
  let c0063 : RawBox := (![158334976000, 157286400000, 27934064640], ![159383552000, 159383552000, 28185722880])
  let c0064 : RawBox := (![158334976000, 157286400000, 27934064640], ![159383552000, 158334976000, 28185722880])
  let c0065 : RawBox := (![158334976000, 158334976000, 27934064640], ![159383552000, 159383552000, 28185722880])
  have hNode0039 : ∃ tree : SourceTree enclose c0039,
      upperSum (treeEntries tree) ≤ 2011378159306483 := by
    have hi : 17 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[17]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0039 2011378159306483 hrow
  have hNode0040 : ∃ tree : SourceTree enclose c0040,
      upperSum (treeEntries tree) ≤ 5999891175384210 := by
    have hi : 18 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[18]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0040 5999891175384210 hrow
  have hNode0038 : ∃ tree : SourceTree enclose c0038,
      upperSum (treeEntries tree) ≤ 8011269334690693 := by
    have hLeft : sourceLeft c0038 = c0039 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0038 = c0040 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (2011378159306483 : ℤ) + 5999891175384210 = 8011269334690693 by decide] using
      (split_upper (enclose := enclose) c0038 (by decide) 2011378159306483 5999891175384210
        (by rw [hLeft]; exact hNode0039)
        (by rw [hRight]; exact hNode0040))
  have hNode0042 : ∃ tree : SourceTree enclose c0042,
      upperSum (treeEntries tree) ≤ 8472527574267780 := by
    have hi : 19 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[19]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0042 8472527574267780 hrow
  have hNode0043 : ∃ tree : SourceTree enclose c0043,
      upperSum (treeEntries tree) ≤ 5091604141711032 := by
    have hi : 20 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[20]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0043 5091604141711032 hrow
  have hNode0041 : ∃ tree : SourceTree enclose c0041,
      upperSum (treeEntries tree) ≤ 13564131715978812 := by
    have hLeft : sourceLeft c0041 = c0042 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0041 = c0043 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (8472527574267780 : ℤ) + 5091604141711032 = 13564131715978812 by decide] using
      (split_upper (enclose := enclose) c0041 (by decide) 8472527574267780 5091604141711032
        (by rw [hLeft]; exact hNode0042)
        (by rw [hRight]; exact hNode0043))
  have hNode0037 : ∃ tree : SourceTree enclose c0037,
      upperSum (treeEntries tree) ≤ 21575401050669505 := by
    have hLeft : sourceLeft c0037 = c0038 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0037 = c0041 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (8011269334690693 : ℤ) + 13564131715978812 = 21575401050669505 by decide] using
      (split_upper (enclose := enclose) c0037 (by decide) 8011269334690693 13564131715978812
        (by rw [hLeft]; exact hNode0038)
        (by rw [hRight]; exact hNode0041))
  have hNode0046 : ∃ tree : SourceTree enclose c0046,
      upperSum (treeEntries tree) ≤ 2240354034558151 := by
    have hi : 21 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[21]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0046 2240354034558151 hrow
  have hNode0047 : ∃ tree : SourceTree enclose c0047,
      upperSum (treeEntries tree) ≤ 6676928842192707 := by
    have hi : 22 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[22]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0047 6676928842192707 hrow
  have hNode0045 : ∃ tree : SourceTree enclose c0045,
      upperSum (treeEntries tree) ≤ 8917282876750858 := by
    have hLeft : sourceLeft c0045 = c0046 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0045 = c0047 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (2240354034558151 : ℤ) + 6676928842192707 = 8917282876750858 by decide] using
      (split_upper (enclose := enclose) c0045 (by decide) 2240354034558151 6676928842192707
        (by rw [hLeft]; exact hNode0046)
        (by rw [hRight]; exact hNode0047))
  have hNode0049 : ∃ tree : SourceTree enclose c0049,
      upperSum (treeEntries tree) ≤ 9428715825986641 := by
    have hi : 23 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[23]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0049 9428715825986641 hrow
  have hNode0050 : ∃ tree : SourceTree enclose c0050,
      upperSum (treeEntries tree) ≤ 5657791342444656 := by
    have hi : 24 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[24]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0050 5657791342444656 hrow
  have hNode0048 : ∃ tree : SourceTree enclose c0048,
      upperSum (treeEntries tree) ≤ 15086507168431297 := by
    have hLeft : sourceLeft c0048 = c0049 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0048 = c0050 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9428715825986641 : ℤ) + 5657791342444656 = 15086507168431297 by decide] using
      (split_upper (enclose := enclose) c0048 (by decide) 9428715825986641 5657791342444656
        (by rw [hLeft]; exact hNode0049)
        (by rw [hRight]; exact hNode0050))
  have hNode0044 : ∃ tree : SourceTree enclose c0044,
      upperSum (treeEntries tree) ≤ 24003790045182155 := by
    have hLeft : sourceLeft c0044 = c0045 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0044 = c0048 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (8917282876750858 : ℤ) + 15086507168431297 = 24003790045182155 by decide] using
      (split_upper (enclose := enclose) c0044 (by decide) 8917282876750858 15086507168431297
        (by rw [hLeft]; exact hNode0045)
        (by rw [hRight]; exact hNode0048))
  have hNode0036 : ∃ tree : SourceTree enclose c0036,
      upperSum (treeEntries tree) ≤ 45579191095851660 := by
    have hLeft : sourceLeft c0036 = c0037 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0036 = c0044 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (21575401050669505 : ℤ) + 24003790045182155 = 45579191095851660 by decide] using
      (split_upper (enclose := enclose) c0036 (by decide) 21575401050669505 24003790045182155
        (by rw [hLeft]; exact hNode0037)
        (by rw [hRight]; exact hNode0044))
  have hNode0054 : ∃ tree : SourceTree enclose c0054,
      upperSum (treeEntries tree) ≤ 2487521598788915 := by
    have hi : 25 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[25]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0054 2487521598788915 hrow
  have hNode0055 : ∃ tree : SourceTree enclose c0055,
      upperSum (treeEntries tree) ≤ 7407368542863157 := by
    have hi : 26 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[26]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0055 7407368542863157 hrow
  have hNode0053 : ∃ tree : SourceTree enclose c0053,
      upperSum (treeEntries tree) ≤ 9894890141652072 := by
    have hLeft : sourceLeft c0053 = c0054 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0053 = c0055 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (2487521598788915 : ℤ) + 7407368542863157 = 9894890141652072 by decide] using
      (split_upper (enclose := enclose) c0053 (by decide) 2487521598788915 7407368542863157
        (by rw [hLeft]; exact hNode0054)
        (by rw [hRight]; exact hNode0055))
  have hNode0057 : ∃ tree : SourceTree enclose c0057,
      upperSum (treeEntries tree) ≤ 10460426150217222 := by
    have hi : 27 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[27]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0057 10460426150217222 hrow
  have hNode0058 : ∃ tree : SourceTree enclose c0058,
      upperSum (treeEntries tree) ≤ 6268055150075233 := by
    have hi : 28 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[28]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0058 6268055150075233 hrow
  have hNode0056 : ∃ tree : SourceTree enclose c0056,
      upperSum (treeEntries tree) ≤ 16728481300292455 := by
    have hLeft : sourceLeft c0056 = c0057 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0056 = c0058 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (10460426150217222 : ℤ) + 6268055150075233 = 16728481300292455 by decide] using
      (split_upper (enclose := enclose) c0056 (by decide) 10460426150217222 6268055150075233
        (by rw [hLeft]; exact hNode0057)
        (by rw [hRight]; exact hNode0058))
  have hNode0052 : ∃ tree : SourceTree enclose c0052,
      upperSum (treeEntries tree) ≤ 26623371441944527 := by
    have hLeft : sourceLeft c0052 = c0053 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0052 = c0056 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9894890141652072 : ℤ) + 16728481300292455 = 26623371441944527 by decide] using
      (split_upper (enclose := enclose) c0052 (by decide) 9894890141652072 16728481300292455
        (by rw [hLeft]; exact hNode0053)
        (by rw [hRight]; exact hNode0056))
  have hNode0061 : ∃ tree : SourceTree enclose c0061,
      upperSum (treeEntries tree) ≤ 2753729269116480 := by
    have hi : 29 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[29]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0061 2753729269116480 hrow
  have hNode0062 : ∃ tree : SourceTree enclose c0062,
      upperSum (treeEntries tree) ≤ 8193710420045447 := by
    have hi : 30 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[30]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0062 8193710420045447 hrow
  have hNode0060 : ∃ tree : SourceTree enclose c0060,
      upperSum (treeEntries tree) ≤ 10947439689161927 := by
    have hLeft : sourceLeft c0060 = c0061 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0060 = c0062 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (2753729269116480 : ℤ) + 8193710420045447 = 10947439689161927 by decide] using
      (split_upper (enclose := enclose) c0060 (by decide) 2753729269116480 8193710420045447
        (by rw [hLeft]; exact hNode0061)
        (by rw [hRight]; exact hNode0062))
  have hNode0064 : ∃ tree : SourceTree enclose c0064,
      upperSum (treeEntries tree) ≤ 11571204724321113 := by
    have hi : 31 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[31]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0064 11571204724321113 hrow
  have hNode0065 : ∃ tree : SourceTree enclose c0065,
      upperSum (treeEntries tree) ≤ 6924462278731977 := by
    have hi : 32 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[32]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0065 6924462278731977 hrow
  have hNode0063 : ∃ tree : SourceTree enclose c0063,
      upperSum (treeEntries tree) ≤ 18495667003053090 := by
    have hLeft : sourceLeft c0063 = c0064 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0063 = c0065 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (11571204724321113 : ℤ) + 6924462278731977 = 18495667003053090 by decide] using
      (split_upper (enclose := enclose) c0063 (by decide) 11571204724321113 6924462278731977
        (by rw [hLeft]; exact hNode0064)
        (by rw [hRight]; exact hNode0065))
  have hNode0059 : ∃ tree : SourceTree enclose c0059,
      upperSum (treeEntries tree) ≤ 29443106692215017 := by
    have hLeft : sourceLeft c0059 = c0060 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0059 = c0063 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (10947439689161927 : ℤ) + 18495667003053090 = 29443106692215017 by decide] using
      (split_upper (enclose := enclose) c0059 (by decide) 10947439689161927 18495667003053090
        (by rw [hLeft]; exact hNode0060)
        (by rw [hRight]; exact hNode0063))
  have hNode0051 : ∃ tree : SourceTree enclose c0051,
      upperSum (treeEntries tree) ≤ 56066478134159544 := by
    have hLeft : sourceLeft c0051 = c0052 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0051 = c0059 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (26623371441944527 : ℤ) + 29443106692215017 = 56066478134159544 by decide] using
      (split_upper (enclose := enclose) c0051 (by decide) 26623371441944527 29443106692215017
        (by rw [hLeft]; exact hNode0052)
        (by rw [hRight]; exact hNode0059))
  have hNode0035 : ∃ tree : SourceTree enclose c0035,
      upperSum (treeEntries tree) ≤ 101645669230011204 := by
    have hLeft : sourceLeft c0035 = c0036 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0035 = c0051 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (45579191095851660 : ℤ) + 56066478134159544 = 101645669230011204 by decide] using
      (split_upper (enclose := enclose) c0035 (by decide) 45579191095851660 56066478134159544
        (by rw [hLeft]; exact hNode0036)
        (by rw [hRight]; exact hNode0051))
  exact hNode0035

private theorem chunk0069 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 28185722880], ![159383552000, 159383552000, 28689039360]),
      upperSum (treeEntries tree) ≤ 68192751572869650 := by
  let c0069 : RawBox := (![157286400000, 157286400000, 28185722880], ![159383552000, 159383552000, 28689039360])
  let c0070 : RawBox := (![157286400000, 157286400000, 28185722880], ![159383552000, 159383552000, 28437381120])
  let c0071 : RawBox := (![157286400000, 157286400000, 28185722880], ![158334976000, 159383552000, 28437381120])
  let c0072 : RawBox := (![157286400000, 157286400000, 28185722880], ![158334976000, 158334976000, 28437381120])
  let c0073 : RawBox := (![157286400000, 158334976000, 28185722880], ![158334976000, 159383552000, 28437381120])
  let c0074 : RawBox := (![158334976000, 157286400000, 28185722880], ![159383552000, 159383552000, 28437381120])
  let c0075 : RawBox := (![158334976000, 157286400000, 28185722880], ![159383552000, 158334976000, 28437381120])
  let c0076 : RawBox := (![158334976000, 158334976000, 28185722880], ![159383552000, 159383552000, 28437381120])
  let c0077 : RawBox := (![157286400000, 157286400000, 28437381120], ![159383552000, 159383552000, 28689039360])
  let c0078 : RawBox := (![157286400000, 157286400000, 28437381120], ![158334976000, 159383552000, 28689039360])
  let c0079 : RawBox := (![157286400000, 157286400000, 28437381120], ![158334976000, 158334976000, 28689039360])
  let c0080 : RawBox := (![157286400000, 158334976000, 28437381120], ![158334976000, 159383552000, 28689039360])
  let c0081 : RawBox := (![158334976000, 157286400000, 28437381120], ![159383552000, 159383552000, 28689039360])
  let c0082 : RawBox := (![158334976000, 157286400000, 28437381120], ![159383552000, 158334976000, 28689039360])
  let c0083 : RawBox := (![158334976000, 158334976000, 28437381120], ![159383552000, 159383552000, 28689039360])
  have hNode0072 : ∃ tree : SourceTree enclose c0072,
      upperSum (treeEntries tree) ≤ 3039853730379950 := by
    have hi : 33 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[33]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0072 3039853730379950 hrow
  have hNode0073 : ∃ tree : SourceTree enclose c0073,
      upperSum (treeEntries tree) ≤ 9038540811265716 := by
    have hi : 34 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[34]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0073 9038540811265716 hrow
  have hNode0071 : ∃ tree : SourceTree enclose c0071,
      upperSum (treeEntries tree) ≤ 12078394541645666 := by
    have hLeft : sourceLeft c0071 = c0072 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0071 = c0073 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (3039853730379950 : ℤ) + 9038540811265716 = 12078394541645666 by decide] using
      (split_upper (enclose := enclose) c0071 (by decide) 3039853730379950 9038540811265716
        (by rw [hLeft]; exact hNode0072)
        (by rw [hRight]; exact hNode0073))
  have hNode0075 : ∃ tree : SourceTree enclose c0075,
      upperSum (treeEntries tree) ≤ 12764721225082089 := by
    have hi : 35 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[35]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0075 12764721225082089 hrow
  have hNode0076 : ∃ tree : SourceTree enclose c0076,
      upperSum (treeEntries tree) ≤ 7629154741215476 := by
    have hi : 36 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[36]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0076 7629154741215476 hrow
  have hNode0074 : ∃ tree : SourceTree enclose c0074,
      upperSum (treeEntries tree) ≤ 20393875966297565 := by
    have hLeft : sourceLeft c0074 = c0075 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0074 = c0076 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (12764721225082089 : ℤ) + 7629154741215476 = 20393875966297565 by decide] using
      (split_upper (enclose := enclose) c0074 (by decide) 12764721225082089 7629154741215476
        (by rw [hLeft]; exact hNode0075)
        (by rw [hRight]; exact hNode0076))
  have hNode0070 : ∃ tree : SourceTree enclose c0070,
      upperSum (treeEntries tree) ≤ 32472270507943231 := by
    have hLeft : sourceLeft c0070 = c0071 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0070 = c0074 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (12078394541645666 : ℤ) + 20393875966297565 = 32472270507943231 by decide] using
      (split_upper (enclose := enclose) c0070 (by decide) 12078394541645666 20393875966297565
        (by rw [hLeft]; exact hNode0071)
        (by rw [hRight]; exact hNode0074))
  have hNode0079 : ∃ tree : SourceTree enclose c0079,
      upperSum (treeEntries tree) ≤ 3346802752575681 := by
    have hi : 37 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[37]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0079 3346802752575681 hrow
  have hNode0080 : ∃ tree : SourceTree enclose c0080,
      upperSum (treeEntries tree) ≤ 9944541692872638 := by
    have hi : 38 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[38]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0080 9944541692872638 hrow
  have hNode0078 : ∃ tree : SourceTree enclose c0078,
      upperSum (treeEntries tree) ≤ 13291344445448319 := by
    have hLeft : sourceLeft c0078 = c0079 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0078 = c0080 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (3346802752575681 : ℤ) + 9944541692872638 = 13291344445448319 by decide] using
      (split_upper (enclose := enclose) c0078 (by decide) 3346802752575681 9944541692872638
        (by rw [hLeft]; exact hNode0079)
        (by rw [hRight]; exact hNode0080))
  have hNode0082 : ∃ tree : SourceTree enclose c0082,
      upperSum (treeEntries tree) ≤ 14044779703051023 := by
    have hi : 39 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[39]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0082 14044779703051023 hrow
  have hNode0083 : ∃ tree : SourceTree enclose c0083,
      upperSum (treeEntries tree) ≤ 8384356916427077 := by
    have hi : 40 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[40]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0083 8384356916427077 hrow
  have hNode0081 : ∃ tree : SourceTree enclose c0081,
      upperSum (treeEntries tree) ≤ 22429136619478100 := by
    have hLeft : sourceLeft c0081 = c0082 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0081 = c0083 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (14044779703051023 : ℤ) + 8384356916427077 = 22429136619478100 by decide] using
      (split_upper (enclose := enclose) c0081 (by decide) 14044779703051023 8384356916427077
        (by rw [hLeft]; exact hNode0082)
        (by rw [hRight]; exact hNode0083))
  have hNode0077 : ∃ tree : SourceTree enclose c0077,
      upperSum (treeEntries tree) ≤ 35720481064926419 := by
    have hLeft : sourceLeft c0077 = c0078 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0077 = c0081 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (13291344445448319 : ℤ) + 22429136619478100 = 35720481064926419 by decide] using
      (split_upper (enclose := enclose) c0077 (by decide) 13291344445448319 22429136619478100
        (by rw [hLeft]; exact hNode0078)
        (by rw [hRight]; exact hNode0081))
  have hNode0069 : ∃ tree : SourceTree enclose c0069,
      upperSum (treeEntries tree) ≤ 68192751572869650 := by
    have hLeft : sourceLeft c0069 = c0070 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0069 = c0077 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (32472270507943231 : ℤ) + 35720481064926419 = 68192751572869650 by decide] using
      (split_upper (enclose := enclose) c0069 (by decide) 32472270507943231 35720481064926419
        (by rw [hLeft]; exact hNode0070)
        (by rw [hRight]; exact hNode0077))
  exact hNode0069

private theorem chunk0084 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 28689039360], ![159383552000, 159383552000, 29192355840]),
      upperSum (treeEntries tree) ≤ 81751268566800689 := by
  let c0084 : RawBox := (![157286400000, 157286400000, 28689039360], ![159383552000, 159383552000, 29192355840])
  let c0085 : RawBox := (![157286400000, 157286400000, 28689039360], ![159383552000, 159383552000, 28940697600])
  let c0086 : RawBox := (![157286400000, 157286400000, 28689039360], ![158334976000, 159383552000, 28940697600])
  let c0087 : RawBox := (![157286400000, 157286400000, 28689039360], ![158334976000, 158334976000, 28940697600])
  let c0088 : RawBox := (![157286400000, 158334976000, 28689039360], ![158334976000, 159383552000, 28940697600])
  let c0089 : RawBox := (![158334976000, 157286400000, 28689039360], ![159383552000, 159383552000, 28940697600])
  let c0090 : RawBox := (![158334976000, 157286400000, 28689039360], ![159383552000, 158334976000, 28940697600])
  let c0091 : RawBox := (![158334976000, 158334976000, 28689039360], ![159383552000, 159383552000, 28940697600])
  let c0092 : RawBox := (![157286400000, 157286400000, 28940697600], ![159383552000, 159383552000, 29192355840])
  let c0093 : RawBox := (![157286400000, 157286400000, 28940697600], ![158334976000, 159383552000, 29192355840])
  let c0094 : RawBox := (![157286400000, 157286400000, 28940697600], ![158334976000, 158334976000, 29192355840])
  let c0095 : RawBox := (![157286400000, 158334976000, 28940697600], ![158334976000, 159383552000, 29192355840])
  let c0096 : RawBox := (![157286400000, 158334976000, 28940697600], ![158334976000, 159383552000, 29066526720])
  let c0097 : RawBox := (![157286400000, 158334976000, 29066526720], ![158334976000, 159383552000, 29192355840])
  let c0098 : RawBox := (![158334976000, 157286400000, 28940697600], ![159383552000, 159383552000, 29192355840])
  let c0099 : RawBox := (![158334976000, 157286400000, 28940697600], ![159383552000, 158334976000, 29192355840])
  let c0100 : RawBox := (![158334976000, 158334976000, 28940697600], ![159383552000, 159383552000, 29192355840])
  have hNode0087 : ∃ tree : SourceTree enclose c0087,
      upperSum (treeEntries tree) ≤ 3675518059678325 := by
    have hi : 41 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[41]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0087 3675518059678325 hrow
  have hNode0088 : ∃ tree : SourceTree enclose c0088,
      upperSum (treeEntries tree) ≤ 10914497909351641 := by
    have hi : 42 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[42]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0088 10914497909351641 hrow
  have hNode0086 : ∃ tree : SourceTree enclose c0086,
      upperSum (treeEntries tree) ≤ 14590015969029966 := by
    have hLeft : sourceLeft c0086 = c0087 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0086 = c0088 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (3675518059678325 : ℤ) + 10914497909351641 = 14590015969029966 by decide] using
      (split_upper (enclose := enclose) c0086 (by decide) 3675518059678325 10914497909351641
        (by rw [hLeft]; exact hNode0087)
        (by rw [hRight]; exact hNode0088))
  have hNode0090 : ∃ tree : SourceTree enclose c0090,
      upperSum (treeEntries tree) ≤ 15415331748400723 := by
    have hi : 43 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[43]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0090 15415331748400723 hrow
  have hNode0091 : ∃ tree : SourceTree enclose c0091,
      upperSum (treeEntries tree) ≤ 9192383225220194 := by
    have hi : 44 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[44]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0091 9192383225220194 hrow
  have hNode0089 : ∃ tree : SourceTree enclose c0089,
      upperSum (treeEntries tree) ≤ 24607714973620917 := by
    have hLeft : sourceLeft c0089 = c0090 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0089 = c0091 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (15415331748400723 : ℤ) + 9192383225220194 = 24607714973620917 by decide] using
      (split_upper (enclose := enclose) c0089 (by decide) 15415331748400723 9192383225220194
        (by rw [hLeft]; exact hNode0090)
        (by rw [hRight]; exact hNode0091))
  have hNode0085 : ∃ tree : SourceTree enclose c0085,
      upperSum (treeEntries tree) ≤ 39197730942650883 := by
    have hLeft : sourceLeft c0085 = c0086 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0085 = c0089 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (14590015969029966 : ℤ) + 24607714973620917 = 39197730942650883 by decide] using
      (split_upper (enclose := enclose) c0085 (by decide) 14590015969029966 24607714973620917
        (by rw [hLeft]; exact hNode0086)
        (by rw [hRight]; exact hNode0089))
  have hNode0094 : ∃ tree : SourceTree enclose c0094,
      upperSum (treeEntries tree) ≤ 4026978358952873 := by
    have hi : 45 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[45]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0094 4026978358952873 hrow
  have hNode0096 : ∃ tree : SourceTree enclose c0096,
      upperSum (treeEntries tree) ≤ 5664473160382245 := by
    have hi : 46 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[46]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0096 5664473160382245 hrow
  have hNode0097 : ∃ tree : SourceTree enclose c0097,
      upperSum (treeEntries tree) ≤ 5925950338268522 := by
    have hi : 47 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[47]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0097 5925950338268522 hrow
  have hNode0095 : ∃ tree : SourceTree enclose c0095,
      upperSum (treeEntries tree) ≤ 11590423498650767 := by
    have hLeft : sourceLeft c0095 = c0096 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0095 = c0097 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (5664473160382245 : ℤ) + 5925950338268522 = 11590423498650767 by decide] using
      (split_upper (enclose := enclose) c0095 (by decide) 5664473160382245 5925950338268522
        (by rw [hLeft]; exact hNode0096)
        (by rw [hRight]; exact hNode0097))
  have hNode0093 : ∃ tree : SourceTree enclose c0093,
      upperSum (treeEntries tree) ≤ 15617401857603640 := by
    have hLeft : sourceLeft c0093 = c0094 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0093 = c0095 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (4026978358952873 : ℤ) + 11590423498650767 = 15617401857603640 by decide] using
      (split_upper (enclose := enclose) c0093 (by decide) 4026978358952873 11590423498650767
        (by rw [hLeft]; exact hNode0094)
        (by rw [hRight]; exact hNode0095))
  have hNode0099 : ∃ tree : SourceTree enclose c0099,
      upperSum (treeEntries tree) ≤ 16880489711031035 := by
    have hi : 48 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[48]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0099 16880489711031035 hrow
  have hNode0100 : ∃ tree : SourceTree enclose c0100,
      upperSum (treeEntries tree) ≤ 10055646055515131 := by
    have hi : 49 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[49]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0100 10055646055515131 hrow
  have hNode0098 : ∃ tree : SourceTree enclose c0098,
      upperSum (treeEntries tree) ≤ 26936135766546166 := by
    have hLeft : sourceLeft c0098 = c0099 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0098 = c0100 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (16880489711031035 : ℤ) + 10055646055515131 = 26936135766546166 by decide] using
      (split_upper (enclose := enclose) c0098 (by decide) 16880489711031035 10055646055515131
        (by rw [hLeft]; exact hNode0099)
        (by rw [hRight]; exact hNode0100))
  have hNode0092 : ∃ tree : SourceTree enclose c0092,
      upperSum (treeEntries tree) ≤ 42553537624149806 := by
    have hLeft : sourceLeft c0092 = c0093 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0092 = c0098 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (15617401857603640 : ℤ) + 26936135766546166 = 42553537624149806 by decide] using
      (split_upper (enclose := enclose) c0092 (by decide) 15617401857603640 26936135766546166
        (by rw [hLeft]; exact hNode0093)
        (by rw [hRight]; exact hNode0098))
  have hNode0084 : ∃ tree : SourceTree enclose c0084,
      upperSum (treeEntries tree) ≤ 81751268566800689 := by
    have hLeft : sourceLeft c0084 = c0085 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0084 = c0092 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (39197730942650883 : ℤ) + 42553537624149806 = 81751268566800689 by decide] using
      (split_upper (enclose := enclose) c0084 (by decide) 39197730942650883 42553537624149806
        (by rw [hLeft]; exact hNode0085)
        (by rw [hRight]; exact hNode0092))
  exact hNode0084

private theorem chunk0102 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 29192355840], ![159383552000, 159383552000, 29695672320]),
      upperSum (treeEntries tree) ≤ 97190759736926919 := by
  let c0102 : RawBox := (![157286400000, 157286400000, 29192355840], ![159383552000, 159383552000, 29695672320])
  let c0103 : RawBox := (![157286400000, 157286400000, 29192355840], ![159383552000, 159383552000, 29444014080])
  let c0104 : RawBox := (![157286400000, 157286400000, 29192355840], ![158334976000, 159383552000, 29444014080])
  let c0105 : RawBox := (![157286400000, 157286400000, 29192355840], ![158334976000, 158334976000, 29444014080])
  let c0106 : RawBox := (![157286400000, 158334976000, 29192355840], ![158334976000, 159383552000, 29444014080])
  let c0107 : RawBox := (![157286400000, 158334976000, 29192355840], ![158334976000, 159383552000, 29318184960])
  let c0108 : RawBox := (![157286400000, 158334976000, 29318184960], ![158334976000, 159383552000, 29444014080])
  let c0109 : RawBox := (![158334976000, 157286400000, 29192355840], ![159383552000, 159383552000, 29444014080])
  let c0110 : RawBox := (![158334976000, 157286400000, 29192355840], ![159383552000, 158334976000, 29444014080])
  let c0111 : RawBox := (![158334976000, 158334976000, 29192355840], ![159383552000, 159383552000, 29444014080])
  let c0112 : RawBox := (![157286400000, 157286400000, 29444014080], ![159383552000, 159383552000, 29695672320])
  let c0113 : RawBox := (![157286400000, 157286400000, 29444014080], ![158334976000, 159383552000, 29695672320])
  let c0114 : RawBox := (![157286400000, 157286400000, 29444014080], ![158334976000, 158334976000, 29695672320])
  let c0115 : RawBox := (![157286400000, 158334976000, 29444014080], ![158334976000, 159383552000, 29695672320])
  let c0116 : RawBox := (![157286400000, 158334976000, 29444014080], ![158334976000, 159383552000, 29569843200])
  let c0117 : RawBox := (![157286400000, 158334976000, 29569843200], ![158334976000, 159383552000, 29695672320])
  let c0118 : RawBox := (![158334976000, 157286400000, 29444014080], ![159383552000, 159383552000, 29695672320])
  let c0119 : RawBox := (![158334976000, 157286400000, 29444014080], ![159383552000, 158334976000, 29695672320])
  let c0120 : RawBox := (![158334976000, 158334976000, 29444014080], ![159383552000, 159383552000, 29695672320])
  have hNode0105 : ∃ tree : SourceTree enclose c0105,
      upperSum (treeEntries tree) ≤ 4402202797827031 := by
    have hi : 50 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[50]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0105 4402202797827031 hrow
  have hNode0107 : ∃ tree : SourceTree enclose c0107,
      upperSum (treeEntries tree) ≤ 6196105211546921 := by
    have hi : 51 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[51]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0107 6196105211546921 hrow
  have hNode0108 : ∃ tree : SourceTree enclose c0108,
      upperSum (treeEntries tree) ≤ 6475131651159416 := by
    have hi : 52 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[52]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0108 6475131651159416 hrow
  have hNode0106 : ∃ tree : SourceTree enclose c0106,
      upperSum (treeEntries tree) ≤ 12671236862706337 := by
    have hLeft : sourceLeft c0106 = c0107 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0106 = c0108 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6196105211546921 : ℤ) + 6475131651159416 = 12671236862706337 by decide] using
      (split_upper (enclose := enclose) c0106 (by decide) 6196105211546921 6475131651159416
        (by rw [hLeft]; exact hNode0107)
        (by rw [hRight]; exact hNode0108))
  have hNode0104 : ∃ tree : SourceTree enclose c0104,
      upperSum (treeEntries tree) ≤ 17073439660533368 := by
    have hLeft : sourceLeft c0104 = c0105 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0104 = c0106 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (4402202797827031 : ℤ) + 12671236862706337 = 17073439660533368 by decide] using
      (split_upper (enclose := enclose) c0104 (by decide) 4402202797827031 12671236862706337
        (by rw [hLeft]; exact hNode0105)
        (by rw [hRight]; exact hNode0106))
  have hNode0110 : ∃ tree : SourceTree enclose c0110,
      upperSum (treeEntries tree) ≤ 18444540657954052 := by
    have hi : 53 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[53]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0110 18444540657954052 hrow
  have hNode0111 : ∃ tree : SourceTree enclose c0111,
      upperSum (treeEntries tree) ≤ 10976664395094527 := by
    have hi : 54 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[54]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0111 10976664395094527 hrow
  have hNode0109 : ∃ tree : SourceTree enclose c0109,
      upperSum (treeEntries tree) ≤ 29421205053048579 := by
    have hLeft : sourceLeft c0109 = c0110 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0109 = c0111 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (18444540657954052 : ℤ) + 10976664395094527 = 29421205053048579 by decide] using
      (split_upper (enclose := enclose) c0109 (by decide) 18444540657954052 10976664395094527
        (by rw [hLeft]; exact hNode0110)
        (by rw [hRight]; exact hNode0111))
  have hNode0103 : ∃ tree : SourceTree enclose c0103,
      upperSum (treeEntries tree) ≤ 46494644713581947 := by
    have hLeft : sourceLeft c0103 = c0104 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0103 = c0109 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (17073439660533368 : ℤ) + 29421205053048579 = 46494644713581947 by decide] using
      (split_upper (enclose := enclose) c0103 (by decide) 17073439660533368 29421205053048579
        (by rw [hLeft]; exact hNode0104)
        (by rw [hRight]; exact hNode0109))
  have hNode0114 : ∃ tree : SourceTree enclose c0114,
      upperSum (treeEntries tree) ≤ 4802254174728376 := by
    have hi : 55 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[55]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0114 4802254174728376 hrow
  have hNode0116 : ∃ tree : SourceTree enclose c0116,
      upperSum (treeEntries tree) ≤ 6763228407665242 := by
    have hi : 56 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[56]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0116 6763228407665242 hrow
  have hNode0117 : ∃ tree : SourceTree enclose c0117,
      upperSum (treeEntries tree) ≤ 7060598119769488 := by
    have hi : 57 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[57]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0117 7060598119769488 hrow
  have hNode0115 : ∃ tree : SourceTree enclose c0115,
      upperSum (treeEntries tree) ≤ 13823826527434730 := by
    have hLeft : sourceLeft c0115 = c0116 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0115 = c0117 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6763228407665242 : ℤ) + 7060598119769488 = 13823826527434730 by decide] using
      (split_upper (enclose := enclose) c0115 (by decide) 6763228407665242 7060598119769488
        (by rw [hLeft]; exact hNode0116)
        (by rw [hRight]; exact hNode0117))
  have hNode0113 : ∃ tree : SourceTree enclose c0113,
      upperSum (treeEntries tree) ≤ 18626080702163106 := by
    have hLeft : sourceLeft c0113 = c0114 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0113 = c0115 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (4802254174728376 : ℤ) + 13823826527434730 = 18626080702163106 by decide] using
      (split_upper (enclose := enclose) c0113 (by decide) 4802254174728376 13823826527434730
        (by rw [hLeft]; exact hNode0114)
        (by rw [hRight]; exact hNode0115))
  have hNode0119 : ∃ tree : SourceTree enclose c0119,
      upperSum (treeEntries tree) ≤ 20111961535844573 := by
    have hi : 58 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[58]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0119 20111961535844573 hrow
  have hNode0120 : ∃ tree : SourceTree enclose c0120,
      upperSum (treeEntries tree) ≤ 11958072785337293 := by
    have hi : 59 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[59]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0120 11958072785337293 hrow
  have hNode0118 : ∃ tree : SourceTree enclose c0118,
      upperSum (treeEntries tree) ≤ 32070034321181866 := by
    have hLeft : sourceLeft c0118 = c0119 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0118 = c0120 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (20111961535844573 : ℤ) + 11958072785337293 = 32070034321181866 by decide] using
      (split_upper (enclose := enclose) c0118 (by decide) 20111961535844573 11958072785337293
        (by rw [hLeft]; exact hNode0119)
        (by rw [hRight]; exact hNode0120))
  have hNode0112 : ∃ tree : SourceTree enclose c0112,
      upperSum (treeEntries tree) ≤ 50696115023344972 := by
    have hLeft : sourceLeft c0112 = c0113 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0112 = c0118 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (18626080702163106 : ℤ) + 32070034321181866 = 50696115023344972 by decide] using
      (split_upper (enclose := enclose) c0112 (by decide) 18626080702163106 32070034321181866
        (by rw [hLeft]; exact hNode0113)
        (by rw [hRight]; exact hNode0118))
  have hNode0102 : ∃ tree : SourceTree enclose c0102,
      upperSum (treeEntries tree) ≤ 97190759736926919 := by
    have hLeft : sourceLeft c0102 = c0103 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0102 = c0112 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (46494644713581947 : ℤ) + 50696115023344972 = 97190759736926919 by decide] using
      (split_upper (enclose := enclose) c0102 (by decide) 46494644713581947 50696115023344972
        (by rw [hLeft]; exact hNode0103)
        (by rw [hRight]; exact hNode0112))
  exact hNode0102

private theorem chunk0121 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 29695672320], ![159383552000, 159383552000, 30198988800]),
      upperSum (treeEntries tree) ≤ 115097673144524374 := by
  let c0121 : RawBox := (![157286400000, 157286400000, 29695672320], ![159383552000, 159383552000, 30198988800])
  let c0122 : RawBox := (![157286400000, 157286400000, 29695672320], ![159383552000, 159383552000, 29947330560])
  let c0123 : RawBox := (![157286400000, 157286400000, 29695672320], ![158334976000, 159383552000, 29947330560])
  let c0124 : RawBox := (![157286400000, 157286400000, 29695672320], ![158334976000, 158334976000, 29947330560])
  let c0125 : RawBox := (![157286400000, 158334976000, 29695672320], ![158334976000, 159383552000, 29947330560])
  let c0126 : RawBox := (![157286400000, 158334976000, 29695672320], ![158334976000, 159383552000, 29821501440])
  let c0127 : RawBox := (![157286400000, 158334976000, 29821501440], ![158334976000, 159383552000, 29947330560])
  let c0128 : RawBox := (![158334976000, 157286400000, 29695672320], ![159383552000, 159383552000, 29947330560])
  let c0129 : RawBox := (![158334976000, 157286400000, 29695672320], ![159383552000, 158334976000, 29947330560])
  let c0130 : RawBox := (![158334976000, 158334976000, 29695672320], ![159383552000, 159383552000, 29947330560])
  let c0131 : RawBox := (![157286400000, 157286400000, 29947330560], ![159383552000, 159383552000, 30198988800])
  let c0132 : RawBox := (![157286400000, 157286400000, 29947330560], ![158334976000, 159383552000, 30198988800])
  let c0133 : RawBox := (![157286400000, 157286400000, 29947330560], ![158334976000, 158334976000, 30198988800])
  let c0134 : RawBox := (![157286400000, 158334976000, 29947330560], ![158334976000, 159383552000, 30198988800])
  let c0135 : RawBox := (![157286400000, 158334976000, 29947330560], ![158334976000, 159383552000, 30073159680])
  let c0136 : RawBox := (![157286400000, 158334976000, 30073159680], ![158334976000, 159383552000, 30198988800])
  let c0137 : RawBox := (![158334976000, 157286400000, 29947330560], ![159383552000, 159383552000, 30198988800])
  let c0138 : RawBox := (![158334976000, 157286400000, 29947330560], ![159383552000, 158334976000, 30198988800])
  let c0139 : RawBox := (![158334976000, 158334976000, 29947330560], ![159383552000, 159383552000, 30198988800])
  have hNode0124 : ∃ tree : SourceTree enclose c0124,
      upperSum (treeEntries tree) ≤ 5228243028485569 := by
    have hi : 60 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[60]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0124 5228243028485569 hrow
  have hNode0126 : ∃ tree : SourceTree enclose c0126,
      upperSum (treeEntries tree) ≤ 7367448517644420 := by
    have hi : 61 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[61]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0126 7367448517644420 hrow
  have hNode0127 : ∃ tree : SourceTree enclose c0127,
      upperSum (treeEntries tree) ≤ 7683992252354204 := by
    have hi : 62 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[62]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0127 7683992252354204 hrow
  have hNode0125 : ∃ tree : SourceTree enclose c0125,
      upperSum (treeEntries tree) ≤ 15051440769998624 := by
    have hLeft : sourceLeft c0125 = c0126 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0125 = c0127 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (7367448517644420 : ℤ) + 7683992252354204 = 15051440769998624 by decide] using
      (split_upper (enclose := enclose) c0125 (by decide) 7367448517644420 7683992252354204
        (by rw [hLeft]; exact hNode0126)
        (by rw [hRight]; exact hNode0127))
  have hNode0123 : ∃ tree : SourceTree enclose c0123,
      upperSum (treeEntries tree) ≤ 20279683798484193 := by
    have hLeft : sourceLeft c0123 = c0124 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0123 = c0125 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (5228243028485569 : ℤ) + 15051440769998624 = 20279683798484193 by decide] using
      (split_upper (enclose := enclose) c0123 (by decide) 5228243028485569 15051440769998624
        (by rw [hLeft]; exact hNode0124)
        (by rw [hRight]; exact hNode0125))
  have hNode0129 : ∃ tree : SourceTree enclose c0129,
      upperSum (treeEntries tree) ≤ 21887435923896041 := by
    have hi : 63 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[63]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0129 21887435923896041 hrow
  have hNode0130 : ∃ tree : SourceTree enclose c0130,
      upperSum (treeEntries tree) ≤ 13002631723810984 := by
    have hi : 64 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[64]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0130 13002631723810984 hrow
  have hNode0128 : ∃ tree : SourceTree enclose c0128,
      upperSum (treeEntries tree) ≤ 34890067647707025 := by
    have hLeft : sourceLeft c0128 = c0129 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0128 = c0130 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (21887435923896041 : ℤ) + 13002631723810984 = 34890067647707025 by decide] using
      (split_upper (enclose := enclose) c0128 (by decide) 21887435923896041 13002631723810984
        (by rw [hLeft]; exact hNode0129)
        (by rw [hRight]; exact hNode0130))
  have hNode0122 : ∃ tree : SourceTree enclose c0122,
      upperSum (treeEntries tree) ≤ 55169751446191218 := by
    have hLeft : sourceLeft c0122 = c0123 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0122 = c0128 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (20279683798484193 : ℤ) + 34890067647707025 = 55169751446191218 by decide] using
      (split_upper (enclose := enclose) c0122 (by decide) 20279683798484193 34890067647707025
        (by rw [hLeft]; exact hNode0123)
        (by rw [hRight]; exact hNode0128))
  have hNode0133 : ∃ tree : SourceTree enclose c0133,
      upperSum (treeEntries tree) ≤ 5681331226193112 := by
    have hi : 65 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[65]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0133 5681331226193112 hrow
  have hNode0135 : ∃ tree : SourceTree enclose c0135,
      upperSum (treeEntries tree) ≤ 8010446879025141 := by
    have hi : 66 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[66]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0135 8010446879025141 hrow
  have hNode0136 : ∃ tree : SourceTree enclose c0136,
      upperSum (treeEntries tree) ≤ 8347035341089777 := by
    have hi : 67 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[67]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0136 8347035341089777 hrow
  have hNode0134 : ∃ tree : SourceTree enclose c0134,
      upperSum (treeEntries tree) ≤ 16357482220114918 := by
    have hLeft : sourceLeft c0134 = c0135 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0134 = c0136 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (8010446879025141 : ℤ) + 8347035341089777 = 16357482220114918 by decide] using
      (split_upper (enclose := enclose) c0134 (by decide) 8010446879025141 8347035341089777
        (by rw [hLeft]; exact hNode0135)
        (by rw [hRight]; exact hNode0136))
  have hNode0132 : ∃ tree : SourceTree enclose c0132,
      upperSum (treeEntries tree) ≤ 22038813446308030 := by
    have hLeft : sourceLeft c0132 = c0133 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0132 = c0134 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (5681331226193112 : ℤ) + 16357482220114918 = 22038813446308030 by decide] using
      (split_upper (enclose := enclose) c0132 (by decide) 5681331226193112 16357482220114918
        (by rw [hLeft]; exact hNode0133)
        (by rw [hRight]; exact hNode0134))
  have hNode0138 : ∃ tree : SourceTree enclose c0138,
      upperSum (treeEntries tree) ≤ 23775870421602250 := by
    have hi : 68 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[68]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0138 23775870421602250 hrow
  have hNode0139 : ∃ tree : SourceTree enclose c0139,
      upperSum (treeEntries tree) ≤ 14113237830422876 := by
    have hi : 69 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[69]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0139 14113237830422876 hrow
  have hNode0137 : ∃ tree : SourceTree enclose c0137,
      upperSum (treeEntries tree) ≤ 37889108252025126 := by
    have hLeft : sourceLeft c0137 = c0138 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0137 = c0139 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (23775870421602250 : ℤ) + 14113237830422876 = 37889108252025126 by decide] using
      (split_upper (enclose := enclose) c0137 (by decide) 23775870421602250 14113237830422876
        (by rw [hLeft]; exact hNode0138)
        (by rw [hRight]; exact hNode0139))
  have hNode0131 : ∃ tree : SourceTree enclose c0131,
      upperSum (treeEntries tree) ≤ 59927921698333156 := by
    have hLeft : sourceLeft c0131 = c0132 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0131 = c0137 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (22038813446308030 : ℤ) + 37889108252025126 = 59927921698333156 by decide] using
      (split_upper (enclose := enclose) c0131 (by decide) 22038813446308030 37889108252025126
        (by rw [hLeft]; exact hNode0132)
        (by rw [hRight]; exact hNode0137))
  have hNode0121 : ∃ tree : SourceTree enclose c0121,
      upperSum (treeEntries tree) ≤ 115097673144524374 := by
    have hLeft : sourceLeft c0121 = c0122 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0121 = c0131 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (55169751446191218 : ℤ) + 59927921698333156 = 115097673144524374 by decide] using
      (split_upper (enclose := enclose) c0121 (by decide) 55169751446191218 59927921698333156
        (by rw [hLeft]; exact hNode0122)
        (by rw [hRight]; exact hNode0131))
  exact hNode0121

private theorem chunk0142 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 30198988800], ![159383552000, 159383552000, 30702305280]),
      upperSum (treeEntries tree) ≤ 134094126387649277 := by
  let c0142 : RawBox := (![157286400000, 157286400000, 30198988800], ![159383552000, 159383552000, 30702305280])
  let c0143 : RawBox := (![157286400000, 157286400000, 30198988800], ![159383552000, 159383552000, 30450647040])
  let c0144 : RawBox := (![157286400000, 157286400000, 30198988800], ![158334976000, 159383552000, 30450647040])
  let c0145 : RawBox := (![157286400000, 157286400000, 30198988800], ![158334976000, 158334976000, 30450647040])
  let c0146 : RawBox := (![157286400000, 158334976000, 30198988800], ![158334976000, 159383552000, 30450647040])
  let c0147 : RawBox := (![157286400000, 158334976000, 30198988800], ![158334976000, 159383552000, 30324817920])
  let c0148 : RawBox := (![157286400000, 158334976000, 30324817920], ![158334976000, 159383552000, 30450647040])
  let c0149 : RawBox := (![158334976000, 157286400000, 30198988800], ![159383552000, 159383552000, 30450647040])
  let c0150 : RawBox := (![158334976000, 157286400000, 30198988800], ![159383552000, 158334976000, 30450647040])
  let c0151 : RawBox := (![158334976000, 157286400000, 30198988800], ![159383552000, 158334976000, 30324817920])
  let c0152 : RawBox := (![158334976000, 157286400000, 30324817920], ![159383552000, 158334976000, 30450647040])
  let c0153 : RawBox := (![158334976000, 158334976000, 30198988800], ![159383552000, 159383552000, 30450647040])
  let c0154 : RawBox := (![157286400000, 157286400000, 30450647040], ![159383552000, 159383552000, 30702305280])
  let c0155 : RawBox := (![157286400000, 157286400000, 30450647040], ![158334976000, 159383552000, 30702305280])
  let c0156 : RawBox := (![157286400000, 157286400000, 30450647040], ![158334976000, 158334976000, 30702305280])
  let c0157 : RawBox := (![157286400000, 158334976000, 30450647040], ![158334976000, 159383552000, 30702305280])
  let c0158 : RawBox := (![157286400000, 158334976000, 30450647040], ![158334976000, 159383552000, 30576476160])
  let c0159 : RawBox := (![157286400000, 158334976000, 30576476160], ![158334976000, 159383552000, 30702305280])
  let c0160 : RawBox := (![158334976000, 157286400000, 30450647040], ![159383552000, 159383552000, 30702305280])
  let c0161 : RawBox := (![158334976000, 157286400000, 30450647040], ![159383552000, 158334976000, 30702305280])
  let c0162 : RawBox := (![158334976000, 157286400000, 30450647040], ![159383552000, 158334976000, 30576476160])
  let c0163 : RawBox := (![158334976000, 157286400000, 30576476160], ![159383552000, 158334976000, 30702305280])
  let c0164 : RawBox := (![158334976000, 158334976000, 30450647040], ![159383552000, 159383552000, 30702305280])
  have hNode0145 : ∃ tree : SourceTree enclose c0145,
      upperSum (treeEntries tree) ≤ 6162736553301978 := by
    have hi : 70 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[70]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0145 6162736553301978 hrow
  have hNode0147 : ∃ tree : SourceTree enclose c0147,
      upperSum (treeEntries tree) ≤ 8693985973189753 := by
    have hi : 71 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[71]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0147 8693985973189753 hrow
  have hNode0148 : ∃ tree : SourceTree enclose c0148,
      upperSum (treeEntries tree) ≤ 9051532964979265 := by
    have hi : 72 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[72]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0148 9051532964979265 hrow
  have hNode0146 : ∃ tree : SourceTree enclose c0146,
      upperSum (treeEntries tree) ≤ 17745518938169018 := by
    have hLeft : sourceLeft c0146 = c0147 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0146 = c0148 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (8693985973189753 : ℤ) + 9051532964979265 = 17745518938169018 by decide] using
      (split_upper (enclose := enclose) c0146 (by decide) 8693985973189753 9051532964979265
        (by rw [hLeft]; exact hNode0147)
        (by rw [hRight]; exact hNode0148))
  have hNode0144 : ∃ tree : SourceTree enclose c0144,
      upperSum (treeEntries tree) ≤ 23908255491470996 := by
    have hLeft : sourceLeft c0144 = c0145 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0144 = c0146 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6162736553301978 : ℤ) + 17745518938169018 = 23908255491470996 by decide] using
      (split_upper (enclose := enclose) c0144 (by decide) 6162736553301978 17745518938169018
        (by rw [hLeft]; exact hNode0145)
        (by rw [hRight]; exact hNode0146))
  have hNode0151 : ∃ tree : SourceTree enclose c0151,
      upperSum (treeEntries tree) ≤ 12336836098744601 := by
    have hi : 73 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[73]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0151 12336836098744601 hrow
  have hNode0152 : ∃ tree : SourceTree enclose c0152,
      upperSum (treeEntries tree) ≤ 12844446495085805 := by
    have hi : 74 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[74]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0152 12844446495085805 hrow
  have hNode0150 : ∃ tree : SourceTree enclose c0150,
      upperSum (treeEntries tree) ≤ 25181282593830406 := by
    have hLeft : sourceLeft c0150 = c0151 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0150 = c0152 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (12336836098744601 : ℤ) + 12844446495085805 = 25181282593830406 by decide] using
      (split_upper (enclose := enclose) c0150 (by decide) 12336836098744601 12844446495085805
        (by rw [hLeft]; exact hNode0151)
        (by rw [hRight]; exact hNode0152))
  have hNode0153 : ∃ tree : SourceTree enclose c0153,
      upperSum (treeEntries tree) ≤ 15292935373520328 := by
    have hi : 75 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[75]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0153 15292935373520328 hrow
  have hNode0149 : ∃ tree : SourceTree enclose c0149,
      upperSum (treeEntries tree) ≤ 40474217967350734 := by
    have hLeft : sourceLeft c0149 = c0150 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0149 = c0153 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (25181282593830406 : ℤ) + 15292935373520328 = 40474217967350734 by decide] using
      (split_upper (enclose := enclose) c0149 (by decide) 25181282593830406 15292935373520328
        (by rw [hLeft]; exact hNode0150)
        (by rw [hRight]; exact hNode0153))
  have hNode0143 : ∃ tree : SourceTree enclose c0143,
      upperSum (treeEntries tree) ≤ 64382473458821730 := by
    have hLeft : sourceLeft c0143 = c0144 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0143 = c0149 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (23908255491470996 : ℤ) + 40474217967350734 = 64382473458821730 by decide] using
      (split_upper (enclose := enclose) c0143 (by decide) 23908255491470996 40474217967350734
        (by rw [hLeft]; exact hNode0144)
        (by rw [hRight]; exact hNode0149))
  have hNode0156 : ∃ tree : SourceTree enclose c0156,
      upperSum (treeEntries tree) ≤ 6673737111335212 := by
    have hi : 76 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[76]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0156 6673737111335212 hrow
  have hNode0158 : ∃ tree : SourceTree enclose c0158,
      upperSum (treeEntries tree) ≤ 9419916803380945 := by
    have hi : 77 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[77]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0158 9419916803380945 hrow
  have hNode0159 : ∃ tree : SourceTree enclose c0159,
      upperSum (treeEntries tree) ≤ 9799383715229625 := by
    have hi : 78 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[78]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0159 9799383715229625 hrow
  have hNode0157 : ∃ tree : SourceTree enclose c0157,
      upperSum (treeEntries tree) ≤ 19219300518610570 := by
    have hLeft : sourceLeft c0157 = c0158 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0157 = c0159 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9419916803380945 : ℤ) + 9799383715229625 = 19219300518610570 by decide] using
      (split_upper (enclose := enclose) c0157 (by decide) 9419916803380945 9799383715229625
        (by rw [hLeft]; exact hNode0158)
        (by rw [hRight]; exact hNode0159))
  have hNode0155 : ∃ tree : SourceTree enclose c0155,
      upperSum (treeEntries tree) ≤ 25893037629945782 := by
    have hLeft : sourceLeft c0155 = c0156 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0155 = c0157 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6673737111335212 : ℤ) + 19219300518610570 = 25893037629945782 by decide] using
      (split_upper (enclose := enclose) c0155 (by decide) 6673737111335212 19219300518610570
        (by rw [hLeft]; exact hNode0156)
        (by rw [hRight]; exact hNode0157))
  have hNode0162 : ∃ tree : SourceTree enclose c0162,
      upperSum (treeEntries tree) ≤ 13367459609311230 := by
    have hi : 79 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[79]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0162 13367459609311230 hrow
  have hNode0163 : ∃ tree : SourceTree enclose c0163,
      upperSum (treeEntries tree) ≤ 13906226594063130 := by
    have hi : 80 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[80]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0163 13906226594063130 hrow
  have hNode0161 : ∃ tree : SourceTree enclose c0161,
      upperSum (treeEntries tree) ≤ 27273686203374360 := by
    have hLeft : sourceLeft c0161 = c0162 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0161 = c0163 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (13367459609311230 : ℤ) + 13906226594063130 = 27273686203374360 by decide] using
      (split_upper (enclose := enclose) c0161 (by decide) 13367459609311230 13906226594063130
        (by rw [hLeft]; exact hNode0162)
        (by rw [hRight]; exact hNode0163))
  have hNode0164 : ∃ tree : SourceTree enclose c0164,
      upperSum (treeEntries tree) ≤ 16544929095507405 := by
    have hi : 81 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[81]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0164 16544929095507405 hrow
  have hNode0160 : ∃ tree : SourceTree enclose c0160,
      upperSum (treeEntries tree) ≤ 43818615298881765 := by
    have hLeft : sourceLeft c0160 = c0161 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0160 = c0164 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (27273686203374360 : ℤ) + 16544929095507405 = 43818615298881765 by decide] using
      (split_upper (enclose := enclose) c0160 (by decide) 27273686203374360 16544929095507405
        (by rw [hLeft]; exact hNode0161)
        (by rw [hRight]; exact hNode0164))
  have hNode0154 : ∃ tree : SourceTree enclose c0154,
      upperSum (treeEntries tree) ≤ 69711652928827547 := by
    have hLeft : sourceLeft c0154 = c0155 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0154 = c0160 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (25893037629945782 : ℤ) + 43818615298881765 = 69711652928827547 by decide] using
      (split_upper (enclose := enclose) c0154 (by decide) 25893037629945782 43818615298881765
        (by rw [hLeft]; exact hNode0155)
        (by rw [hRight]; exact hNode0160))
  have hNode0142 : ∃ tree : SourceTree enclose c0142,
      upperSum (treeEntries tree) ≤ 134094126387649277 := by
    have hLeft : sourceLeft c0142 = c0143 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0142 = c0154 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (64382473458821730 : ℤ) + 69711652928827547 = 134094126387649277 by decide] using
      (split_upper (enclose := enclose) c0142 (by decide) 64382473458821730 69711652928827547
        (by rw [hLeft]; exact hNode0143)
        (by rw [hRight]; exact hNode0154))
  exact hNode0142

private theorem chunk0165 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 30702305280], ![159383552000, 159383552000, 31205621760]),
      upperSum (treeEntries tree) ≤ 156721080787589197 := by
  let c0165 : RawBox := (![157286400000, 157286400000, 30702305280], ![159383552000, 159383552000, 31205621760])
  let c0166 : RawBox := (![157286400000, 157286400000, 30702305280], ![159383552000, 159383552000, 30953963520])
  let c0167 : RawBox := (![157286400000, 157286400000, 30702305280], ![158334976000, 159383552000, 30953963520])
  let c0168 : RawBox := (![157286400000, 157286400000, 30702305280], ![158334976000, 158334976000, 30953963520])
  let c0169 : RawBox := (![157286400000, 158334976000, 30702305280], ![158334976000, 159383552000, 30953963520])
  let c0170 : RawBox := (![157286400000, 158334976000, 30702305280], ![158334976000, 159383552000, 30828134400])
  let c0171 : RawBox := (![157286400000, 158334976000, 30828134400], ![158334976000, 159383552000, 30953963520])
  let c0172 : RawBox := (![158334976000, 157286400000, 30702305280], ![159383552000, 159383552000, 30953963520])
  let c0173 : RawBox := (![158334976000, 157286400000, 30702305280], ![159383552000, 158334976000, 30953963520])
  let c0174 : RawBox := (![158334976000, 157286400000, 30702305280], ![159383552000, 158334976000, 30828134400])
  let c0175 : RawBox := (![158334976000, 157286400000, 30828134400], ![159383552000, 158334976000, 30953963520])
  let c0176 : RawBox := (![158334976000, 158334976000, 30702305280], ![159383552000, 159383552000, 30953963520])
  let c0177 : RawBox := (![157286400000, 157286400000, 30953963520], ![159383552000, 159383552000, 31205621760])
  let c0178 : RawBox := (![157286400000, 157286400000, 30953963520], ![158334976000, 159383552000, 31205621760])
  let c0179 : RawBox := (![157286400000, 157286400000, 30953963520], ![158334976000, 158334976000, 31205621760])
  let c0180 : RawBox := (![157286400000, 158334976000, 30953963520], ![158334976000, 159383552000, 31205621760])
  let c0181 : RawBox := (![157286400000, 158334976000, 30953963520], ![158334976000, 159383552000, 31079792640])
  let c0182 : RawBox := (![157286400000, 158334976000, 31079792640], ![158334976000, 159383552000, 31205621760])
  let c0183 : RawBox := (![158334976000, 157286400000, 30953963520], ![159383552000, 159383552000, 31205621760])
  let c0184 : RawBox := (![158334976000, 157286400000, 30953963520], ![159383552000, 158334976000, 31205621760])
  let c0185 : RawBox := (![158334976000, 157286400000, 30953963520], ![159383552000, 158334976000, 31079792640])
  let c0186 : RawBox := (![158334976000, 157286400000, 31079792640], ![159383552000, 158334976000, 31205621760])
  let c0187 : RawBox := (![158334976000, 158334976000, 30953963520], ![159383552000, 159383552000, 31205621760])
  have hNode0168 : ∃ tree : SourceTree enclose c0168,
      upperSum (treeEntries tree) ≤ 7215676697551650 := by
    have hi : 82 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[82]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0168 7215676697551650 hrow
  have hNode0170 : ∃ tree : SourceTree enclose c0170,
      upperSum (treeEntries tree) ≤ 10190186570511994 := by
    have hi : 83 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[83]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0170 10190186570511994 hrow
  have hNode0171 : ∃ tree : SourceTree enclose c0171,
      upperSum (treeEntries tree) ≤ 10592585061276428 := by
    have hi : 84 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[84]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0171 10592585061276428 hrow
  have hNode0169 : ∃ tree : SourceTree enclose c0169,
      upperSum (treeEntries tree) ≤ 20782771631788422 := by
    have hLeft : sourceLeft c0169 = c0170 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0169 = c0171 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (10190186570511994 : ℤ) + 10592585061276428 = 20782771631788422 by decide] using
      (split_upper (enclose := enclose) c0169 (by decide) 10190186570511994 10592585061276428
        (by rw [hLeft]; exact hNode0170)
        (by rw [hRight]; exact hNode0171))
  have hNode0167 : ∃ tree : SourceTree enclose c0167,
      upperSum (treeEntries tree) ≤ 27998448329340072 := by
    have hLeft : sourceLeft c0167 = c0168 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0167 = c0169 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (7215676697551650 : ℤ) + 20782771631788422 = 27998448329340072 by decide] using
      (split_upper (enclose := enclose) c0167 (by decide) 7215676697551650 20782771631788422
        (by rw [hLeft]; exact hNode0168)
        (by rw [hRight]; exact hNode0169))
  have hNode0174 : ∃ tree : SourceTree enclose c0174,
      upperSum (treeEntries tree) ≤ 14461107834739834 := by
    have hi : 85 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[85]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0174 14461107834739834 hrow
  have hNode0175 : ∃ tree : SourceTree enclose c0175,
      upperSum (treeEntries tree) ≤ 15032472705457920 := by
    have hi : 86 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[86]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0175 15032472705457920 hrow
  have hNode0173 : ∃ tree : SourceTree enclose c0173,
      upperSum (treeEntries tree) ≤ 29493580540197754 := by
    have hLeft : sourceLeft c0173 = c0174 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0173 = c0175 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (14461107834739834 : ℤ) + 15032472705457920 = 29493580540197754 by decide] using
      (split_upper (enclose := enclose) c0173 (by decide) 14461107834739834 15032472705457920
        (by rw [hLeft]; exact hNode0174)
        (by rw [hRight]; exact hNode0175))
  have hNode0176 : ∃ tree : SourceTree enclose c0176,
      upperSum (treeEntries tree) ≤ 17872597783460450 := by
    have hi : 87 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[87]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0176 17872597783460450 hrow
  have hNode0172 : ∃ tree : SourceTree enclose c0172,
      upperSum (treeEntries tree) ≤ 47366178323658204 := by
    have hLeft : sourceLeft c0172 = c0173 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0172 = c0176 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (29493580540197754 : ℤ) + 17872597783460450 = 47366178323658204 by decide] using
      (split_upper (enclose := enclose) c0172 (by decide) 29493580540197754 17872597783460450
        (by rw [hLeft]; exact hNode0173)
        (by rw [hRight]; exact hNode0176))
  have hNode0166 : ∃ tree : SourceTree enclose c0166,
      upperSum (treeEntries tree) ≤ 75364626652998276 := by
    have hLeft : sourceLeft c0166 = c0167 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0166 = c0172 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (27998448329340072 : ℤ) + 47366178323658204 = 75364626652998276 by decide] using
      (split_upper (enclose := enclose) c0166 (by decide) 27998448329340072 47366178323658204
        (by rw [hLeft]; exact hNode0167)
        (by rw [hRight]; exact hNode0172))
  have hNode0179 : ∃ tree : SourceTree enclose c0179,
      upperSum (treeEntries tree) ≤ 7789969707139787 := by
    have hi : 88 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[88]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0179 7789969707139787 hrow
  have hNode0181 : ∃ tree : SourceTree enclose c0181,
      upperSum (treeEntries tree) ≤ 11006845894586773 := by
    have hi : 89 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[89]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0181 11006845894586773 hrow
  have hNode0182 : ∃ tree : SourceTree enclose c0182,
      upperSum (treeEntries tree) ≤ 11433243057306663 := by
    have hi : 90 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[90]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0182 11433243057306663 hrow
  have hNode0180 : ∃ tree : SourceTree enclose c0180,
      upperSum (treeEntries tree) ≤ 22440088951893436 := by
    have hLeft : sourceLeft c0180 = c0181 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0180 = c0182 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (11006845894586773 : ℤ) + 11433243057306663 = 22440088951893436 by decide] using
      (split_upper (enclose := enclose) c0180 (by decide) 11006845894586773 11433243057306663
        (by rw [hLeft]; exact hNode0181)
        (by rw [hRight]; exact hNode0182))
  have hNode0178 : ∃ tree : SourceTree enclose c0178,
      upperSum (treeEntries tree) ≤ 30230058659033223 := by
    have hLeft : sourceLeft c0178 = c0179 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0178 = c0180 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (7789969707139787 : ℤ) + 22440088951893436 = 30230058659033223 by decide] using
      (split_upper (enclose := enclose) c0178 (by decide) 7789969707139787 22440088951893436
        (by rw [hLeft]; exact hNode0179)
        (by rw [hRight]; exact hNode0180))
  have hNode0185 : ∃ tree : SourceTree enclose c0185,
      upperSum (treeEntries tree) ≤ 15620701622139293 := by
    have hi : 91 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[91]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0185 15620701622139293 hrow
  have hNode0186 : ∃ tree : SourceTree enclose c0186,
      upperSum (treeEntries tree) ≤ 16226184576005846 := by
    have hi : 92 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[92]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0186 16226184576005846 hrow
  have hNode0184 : ∃ tree : SourceTree enclose c0184,
      upperSum (treeEntries tree) ≤ 31846886198145139 := by
    have hLeft : sourceLeft c0184 = c0185 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0184 = c0186 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (15620701622139293 : ℤ) + 16226184576005846 = 31846886198145139 by decide] using
      (split_upper (enclose := enclose) c0184 (by decide) 15620701622139293 16226184576005846
        (by rw [hLeft]; exact hNode0185)
        (by rw [hRight]; exact hNode0186))
  have hNode0187 : ∃ tree : SourceTree enclose c0187,
      upperSum (treeEntries tree) ≤ 19279509277412559 := by
    have hi : 93 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[93]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0187 19279509277412559 hrow
  have hNode0183 : ∃ tree : SourceTree enclose c0183,
      upperSum (treeEntries tree) ≤ 51126395475557698 := by
    have hLeft : sourceLeft c0183 = c0184 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0183 = c0187 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (31846886198145139 : ℤ) + 19279509277412559 = 51126395475557698 by decide] using
      (split_upper (enclose := enclose) c0183 (by decide) 31846886198145139 19279509277412559
        (by rw [hLeft]; exact hNode0184)
        (by rw [hRight]; exact hNode0187))
  have hNode0177 : ∃ tree : SourceTree enclose c0177,
      upperSum (treeEntries tree) ≤ 81356454134590921 := by
    have hLeft : sourceLeft c0177 = c0178 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0177 = c0183 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (30230058659033223 : ℤ) + 51126395475557698 = 81356454134590921 by decide] using
      (split_upper (enclose := enclose) c0177 (by decide) 30230058659033223 51126395475557698
        (by rw [hLeft]; exact hNode0178)
        (by rw [hRight]; exact hNode0183))
  have hNode0165 : ∃ tree : SourceTree enclose c0165,
      upperSum (treeEntries tree) ≤ 156721080787589197 := by
    have hLeft : sourceLeft c0165 = c0166 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0165 = c0177 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (75364626652998276 : ℤ) + 81356454134590921 = 156721080787589197 by decide] using
      (split_upper (enclose := enclose) c0165 (by decide) 75364626652998276 81356454134590921
        (by rw [hLeft]; exact hNode0166)
        (by rw [hRight]; exact hNode0177))
  exact hNode0165

private theorem chunk0189 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 31205621760], ![159383552000, 159383552000, 31708938240]),
      upperSum (treeEntries tree) ≤ 156957636474822301 := by
  let c0189 : RawBox := (![157286400000, 157286400000, 31205621760], ![159383552000, 159383552000, 31708938240])
  let c0190 : RawBox := (![157286400000, 157286400000, 31205621760], ![159383552000, 159383552000, 31457280000])
  let c0191 : RawBox := (![157286400000, 157286400000, 31205621760], ![158334976000, 159383552000, 31457280000])
  let c0192 : RawBox := (![157286400000, 157286400000, 31205621760], ![158334976000, 158334976000, 31457280000])
  let c0193 : RawBox := (![157286400000, 158334976000, 31205621760], ![158334976000, 159383552000, 31457280000])
  let c0194 : RawBox := (![157286400000, 158334976000, 31205621760], ![158334976000, 159383552000, 31331450880])
  let c0195 : RawBox := (![157286400000, 158334976000, 31205621760], ![157810688000, 159383552000, 31331450880])
  let c0196 : RawBox := (![157810688000, 158334976000, 31205621760], ![158334976000, 159383552000, 31331450880])
  let c0197 : RawBox := (![157286400000, 158334976000, 31331450880], ![158334976000, 159383552000, 31457280000])
  let c0198 : RawBox := (![157286400000, 158334976000, 31331450880], ![157810688000, 159383552000, 31457280000])
  let c0199 : RawBox := (![157810688000, 158334976000, 31331450880], ![158334976000, 159383552000, 31457280000])
  let c0200 : RawBox := (![158334976000, 157286400000, 31205621760], ![159383552000, 159383552000, 31457280000])
  let c0201 : RawBox := (![158334976000, 157286400000, 31205621760], ![159383552000, 158334976000, 31457280000])
  let c0202 : RawBox := (![158334976000, 157286400000, 31205621760], ![159383552000, 158334976000, 31331450880])
  let c0203 : RawBox := (![158334976000, 157286400000, 31331450880], ![159383552000, 158334976000, 31457280000])
  let c0204 : RawBox := (![158334976000, 158334976000, 31205621760], ![159383552000, 159383552000, 31457280000])
  let c0205 : RawBox := (![157286400000, 157286400000, 31457280000], ![159383552000, 159383552000, 31708938240])
  let c0206 : RawBox := (![157286400000, 157286400000, 31457280000], ![158334976000, 159383552000, 31708938240])
  let c0207 : RawBox := (![157286400000, 157286400000, 31457280000], ![158334976000, 158334976000, 31708938240])
  let c0208 : RawBox := (![157286400000, 158334976000, 31457280000], ![158334976000, 159383552000, 31708938240])
  let c0209 : RawBox := (![157286400000, 158334976000, 31457280000], ![158334976000, 159383552000, 31583109120])
  let c0210 : RawBox := (![157286400000, 158334976000, 31457280000], ![157810688000, 159383552000, 31583109120])
  let c0211 : RawBox := (![157810688000, 158334976000, 31457280000], ![158334976000, 159383552000, 31583109120])
  let c0212 : RawBox := (![157286400000, 158334976000, 31583109120], ![158334976000, 159383552000, 31708938240])
  let c0213 : RawBox := (![157286400000, 158334976000, 31583109120], ![157810688000, 159383552000, 31708938240])
  let c0214 : RawBox := (![157810688000, 158334976000, 31583109120], ![158334976000, 159383552000, 31708938240])
  let c0215 : RawBox := (![158334976000, 157286400000, 31457280000], ![159383552000, 159383552000, 31708938240])
  let c0216 : RawBox := (![158334976000, 157286400000, 31457280000], ![159383552000, 158334976000, 31708938240])
  let c0217 : RawBox := (![158334976000, 157286400000, 31457280000], ![159383552000, 158334976000, 31583109120])
  let c0218 : RawBox := (![158334976000, 157286400000, 31583109120], ![159383552000, 158334976000, 31708938240])
  let c0219 : RawBox := (![158334976000, 158334976000, 31457280000], ![159383552000, 159383552000, 31708938240])
  have hNode0192 : ∃ tree : SourceTree enclose c0192,
      upperSum (treeEntries tree) ≤ 8398107455421768 := by
    have hi : 94 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[94]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0192 8398107455421768 hrow
  have hNode0195 : ∃ tree : SourceTree enclose c0195,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 95 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[95]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0195 0 hrow
  have hNode0196 : ∃ tree : SourceTree enclose c0196,
      upperSum (treeEntries tree) ≤ 5926168661925119 := by
    have hi : 96 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[96]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0196 5926168661925119 hrow
  have hNode0194 : ∃ tree : SourceTree enclose c0194,
      upperSum (treeEntries tree) ≤ 5926168661925119 := by
    have hLeft : sourceLeft c0194 = c0195 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0194 = c0196 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 5926168661925119 = 5926168661925119 by decide] using
      (split_upper (enclose := enclose) c0194 (by decide) 0 5926168661925119
        (by rw [hLeft]; exact hNode0195)
        (by rw [hRight]; exact hNode0196))
  have hNode0198 : ∃ tree : SourceTree enclose c0198,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 97 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[97]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0198 0 hrow
  have hNode0199 : ∃ tree : SourceTree enclose c0199,
      upperSum (treeEntries tree) ≤ 6151555147003319 := by
    have hi : 98 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[98]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0199 6151555147003319 hrow
  have hNode0197 : ∃ tree : SourceTree enclose c0197,
      upperSum (treeEntries tree) ≤ 6151555147003319 := by
    have hLeft : sourceLeft c0197 = c0198 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0197 = c0199 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 6151555147003319 = 6151555147003319 by decide] using
      (split_upper (enclose := enclose) c0197 (by decide) 0 6151555147003319
        (by rw [hLeft]; exact hNode0198)
        (by rw [hRight]; exact hNode0199))
  have hNode0193 : ∃ tree : SourceTree enclose c0193,
      upperSum (treeEntries tree) ≤ 12077723808928438 := by
    have hLeft : sourceLeft c0193 = c0194 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0193 = c0197 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (5926168661925119 : ℤ) + 6151555147003319 = 12077723808928438 by decide] using
      (split_upper (enclose := enclose) c0193 (by decide) 5926168661925119 6151555147003319
        (by rw [hLeft]; exact hNode0194)
        (by rw [hRight]; exact hNode0197))
  have hNode0191 : ∃ tree : SourceTree enclose c0191,
      upperSum (treeEntries tree) ≤ 20475831264350206 := by
    have hLeft : sourceLeft c0191 = c0192 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0191 = c0193 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (8398107455421768 : ℤ) + 12077723808928438 = 20475831264350206 by decide] using
      (split_upper (enclose := enclose) c0191 (by decide) 8398107455421768 12077723808928438
        (by rw [hLeft]; exact hNode0192)
        (by rw [hRight]; exact hNode0193))
  have hNode0202 : ∃ tree : SourceTree enclose c0202,
      upperSum (treeEntries tree) ≤ 16849322967268066 := by
    have hi : 99 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[99]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0202 16849322967268066 hrow
  have hNode0203 : ∃ tree : SourceTree enclose c0203,
      upperSum (treeEntries tree) ≤ 17490529634240656 := by
    have hi : 100 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[100]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0203 17490529634240656 hrow
  have hNode0201 : ∃ tree : SourceTree enclose c0201,
      upperSum (treeEntries tree) ≤ 34339852601508722 := by
    have hLeft : sourceLeft c0201 = c0202 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0201 = c0203 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (16849322967268066 : ℤ) + 17490529634240656 = 34339852601508722 by decide] using
      (split_upper (enclose := enclose) c0201 (by decide) 16849322967268066 17490529634240656
        (by rw [hLeft]; exact hNode0202)
        (by rw [hRight]; exact hNode0203))
  have hNode0204 : ∃ tree : SourceTree enclose c0204,
      upperSum (treeEntries tree) ≤ 20769436235049212 := by
    have hi : 101 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[101]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0204 20769436235049212 hrow
  have hNode0200 : ∃ tree : SourceTree enclose c0200,
      upperSum (treeEntries tree) ≤ 55109288836557934 := by
    have hLeft : sourceLeft c0200 = c0201 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0200 = c0204 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (34339852601508722 : ℤ) + 20769436235049212 = 55109288836557934 by decide] using
      (split_upper (enclose := enclose) c0200 (by decide) 34339852601508722 20769436235049212
        (by rw [hLeft]; exact hNode0201)
        (by rw [hRight]; exact hNode0204))
  have hNode0190 : ∃ tree : SourceTree enclose c0190,
      upperSum (treeEntries tree) ≤ 75585120100908140 := by
    have hLeft : sourceLeft c0190 = c0191 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0190 = c0200 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (20475831264350206 : ℤ) + 55109288836557934 = 75585120100908140 by decide] using
      (split_upper (enclose := enclose) c0190 (by decide) 20475831264350206 55109288836557934
        (by rw [hLeft]; exact hNode0191)
        (by rw [hRight]; exact hNode0200))
  have hNode0207 : ∃ tree : SourceTree enclose c0207,
      upperSum (treeEntries tree) ≤ 9041664915270432 := by
    have hi : 102 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[102]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0207 9041664915270432 hrow
  have hNode0210 : ∃ tree : SourceTree enclose c0210,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 103 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[103]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0210 0 hrow
  have hNode0211 : ∃ tree : SourceTree enclose c0211,
      upperSum (treeEntries tree) ≤ 6383433596001796 := by
    have hi : 104 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[104]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0211 6383433596001796 hrow
  have hNode0209 : ∃ tree : SourceTree enclose c0209,
      upperSum (treeEntries tree) ≤ 6383433596001796 := by
    have hLeft : sourceLeft c0209 = c0210 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0209 = c0211 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 6383433596001796 = 6383433596001796 by decide] using
      (split_upper (enclose := enclose) c0209 (by decide) 0 6383433596001796
        (by rw [hLeft]; exact hNode0210)
        (by rw [hRight]; exact hNode0211))
  have hNode0213 : ∃ tree : SourceTree enclose c0213,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 105 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[105]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0213 0 hrow
  have hNode0214 : ∃ tree : SourceTree enclose c0214,
      upperSum (treeEntries tree) ≤ 6621956974602341 := by
    have hi : 106 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[106]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0214 6621956974602341 hrow
  have hNode0212 : ∃ tree : SourceTree enclose c0212,
      upperSum (treeEntries tree) ≤ 6621956974602341 := by
    have hLeft : sourceLeft c0212 = c0213 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0212 = c0214 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 6621956974602341 = 6621956974602341 by decide] using
      (split_upper (enclose := enclose) c0212 (by decide) 0 6621956974602341
        (by rw [hLeft]; exact hNode0213)
        (by rw [hRight]; exact hNode0214))
  have hNode0208 : ∃ tree : SourceTree enclose c0208,
      upperSum (treeEntries tree) ≤ 13005390570604137 := by
    have hLeft : sourceLeft c0208 = c0209 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0208 = c0212 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6383433596001796 : ℤ) + 6621956974602341 = 13005390570604137 by decide] using
      (split_upper (enclose := enclose) c0208 (by decide) 6383433596001796 6621956974602341
        (by rw [hLeft]; exact hNode0209)
        (by rw [hRight]; exact hNode0212))
  have hNode0206 : ∃ tree : SourceTree enclose c0206,
      upperSum (treeEntries tree) ≤ 22047055485874569 := by
    have hLeft : sourceLeft c0206 = c0207 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0206 = c0208 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9041664915270432 : ℤ) + 13005390570604137 = 22047055485874569 by decide] using
      (split_upper (enclose := enclose) c0206 (by decide) 9041664915270432 13005390570604137
        (by rw [hLeft]; exact hNode0207)
        (by rw [hRight]; exact hNode0208))
  have hNode0217 : ∃ tree : SourceTree enclose c0217,
      upperSum (treeEntries tree) ≤ 18150228656746590 := by
    have hi : 107 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[107]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0217 18150228656746590 hrow
  have hNode0218 : ∃ tree : SourceTree enclose c0218,
      upperSum (treeEntries tree) ≤ 18828857176175186 := by
    have hi : 108 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[108]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0218 18828857176175186 hrow
  have hNode0216 : ∃ tree : SourceTree enclose c0216,
      upperSum (treeEntries tree) ≤ 36979085832921776 := by
    have hLeft : sourceLeft c0216 = c0217 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0216 = c0218 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (18150228656746590 : ℤ) + 18828857176175186 = 36979085832921776 by decide] using
      (split_upper (enclose := enclose) c0216 (by decide) 18150228656746590 18828857176175186
        (by rw [hLeft]; exact hNode0217)
        (by rw [hRight]; exact hNode0218))
  have hNode0219 : ∃ tree : SourceTree enclose c0219,
      upperSum (treeEntries tree) ≤ 22346375055117816 := by
    have hi : 109 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[109]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0219 22346375055117816 hrow
  have hNode0215 : ∃ tree : SourceTree enclose c0215,
      upperSum (treeEntries tree) ≤ 59325460888039592 := by
    have hLeft : sourceLeft c0215 = c0216 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0215 = c0219 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (36979085832921776 : ℤ) + 22346375055117816 = 59325460888039592 by decide] using
      (split_upper (enclose := enclose) c0215 (by decide) 36979085832921776 22346375055117816
        (by rw [hLeft]; exact hNode0216)
        (by rw [hRight]; exact hNode0219))
  have hNode0205 : ∃ tree : SourceTree enclose c0205,
      upperSum (treeEntries tree) ≤ 81372516373914161 := by
    have hLeft : sourceLeft c0205 = c0206 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0205 = c0215 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (22047055485874569 : ℤ) + 59325460888039592 = 81372516373914161 by decide] using
      (split_upper (enclose := enclose) c0205 (by decide) 22047055485874569 59325460888039592
        (by rw [hLeft]; exact hNode0206)
        (by rw [hRight]; exact hNode0215))
  have hNode0189 : ∃ tree : SourceTree enclose c0189,
      upperSum (treeEntries tree) ≤ 156957636474822301 := by
    have hLeft : sourceLeft c0189 = c0190 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0189 = c0205 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (75585120100908140 : ℤ) + 81372516373914161 = 156957636474822301 by decide] using
      (split_upper (enclose := enclose) c0189 (by decide) 75585120100908140 81372516373914161
        (by rw [hLeft]; exact hNode0190)
        (by rw [hRight]; exact hNode0205))
  exact hNode0189

private theorem chunk0221 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 31708938240], ![159383552000, 159383552000, 31960596480]),
      upperSum (treeEntries tree) ≤ 87036860462161773 := by
  let c0221 : RawBox := (![157286400000, 157286400000, 31708938240], ![159383552000, 159383552000, 31960596480])
  let c0222 : RawBox := (![157286400000, 157286400000, 31708938240], ![158334976000, 159383552000, 31960596480])
  let c0223 : RawBox := (![157286400000, 157286400000, 31708938240], ![158334976000, 158334976000, 31960596480])
  let c0224 : RawBox := (![157286400000, 158334976000, 31708938240], ![158334976000, 159383552000, 31960596480])
  let c0225 : RawBox := (![157286400000, 158334976000, 31708938240], ![158334976000, 159383552000, 31834767360])
  let c0226 : RawBox := (![157286400000, 158334976000, 31708938240], ![157810688000, 159383552000, 31834767360])
  let c0227 : RawBox := (![157810688000, 158334976000, 31708938240], ![158334976000, 159383552000, 31834767360])
  let c0228 : RawBox := (![157286400000, 158334976000, 31834767360], ![158334976000, 159383552000, 31960596480])
  let c0229 : RawBox := (![157286400000, 158334976000, 31834767360], ![157810688000, 159383552000, 31960596480])
  let c0230 : RawBox := (![157810688000, 158334976000, 31834767360], ![158334976000, 159383552000, 31960596480])
  let c0231 : RawBox := (![158334976000, 157286400000, 31708938240], ![159383552000, 159383552000, 31960596480])
  let c0232 : RawBox := (![158334976000, 157286400000, 31708938240], ![159383552000, 158334976000, 31960596480])
  let c0233 : RawBox := (![158334976000, 157286400000, 31708938240], ![159383552000, 158334976000, 31834767360])
  let c0234 : RawBox := (![158334976000, 157286400000, 31834767360], ![159383552000, 158334976000, 31960596480])
  let c0235 : RawBox := (![158334976000, 158334976000, 31708938240], ![159383552000, 159383552000, 31960596480])
  let c0236 : RawBox := (![158334976000, 158334976000, 31708938240], ![159383552000, 159383552000, 31834767360])
  let c0237 : RawBox := (![158334976000, 158334976000, 31834767360], ![159383552000, 159383552000, 31960596480])
  have hNode0223 : ∃ tree : SourceTree enclose c0223,
      upperSum (treeEntries tree) ≤ 9722307068034872 := by
    have hi : 110 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[110]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0223 9722307068034872 hrow
  have hNode0226 : ∃ tree : SourceTree enclose c0226,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 111 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[111]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0226 0 hrow
  have hNode0227 : ∃ tree : SourceTree enclose c0227,
      upperSum (treeEntries tree) ≤ 6867283089062267 := by
    have hi : 112 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[112]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0227 6867283089062267 hrow
  have hNode0225 : ∃ tree : SourceTree enclose c0225,
      upperSum (treeEntries tree) ≤ 6867283089062267 := by
    have hLeft : sourceLeft c0225 = c0226 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0225 = c0227 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 6867283089062267 = 6867283089062267 by decide] using
      (split_upper (enclose := enclose) c0225 (by decide) 0 6867283089062267
        (by rw [hLeft]; exact hNode0226)
        (by rw [hRight]; exact hNode0227))
  have hNode0229 : ∃ tree : SourceTree enclose c0229,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 113 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[113]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0229 0 hrow
  have hNode0230 : ∃ tree : SourceTree enclose c0230,
      upperSum (treeEntries tree) ≤ 7119574021599253 := by
    have hi : 114 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[114]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0230 7119574021599253 hrow
  have hNode0228 : ∃ tree : SourceTree enclose c0228,
      upperSum (treeEntries tree) ≤ 7119574021599253 := by
    have hLeft : sourceLeft c0228 = c0229 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0228 = c0230 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 7119574021599253 = 7119574021599253 by decide] using
      (split_upper (enclose := enclose) c0228 (by decide) 0 7119574021599253
        (by rw [hLeft]; exact hNode0229)
        (by rw [hRight]; exact hNode0230))
  have hNode0224 : ∃ tree : SourceTree enclose c0224,
      upperSum (treeEntries tree) ≤ 13986857110661520 := by
    have hLeft : sourceLeft c0224 = c0225 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0224 = c0228 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (6867283089062267 : ℤ) + 7119574021599253 = 13986857110661520 by decide] using
      (split_upper (enclose := enclose) c0224 (by decide) 6867283089062267 7119574021599253
        (by rw [hLeft]; exact hNode0225)
        (by rw [hRight]; exact hNode0228))
  have hNode0222 : ∃ tree : SourceTree enclose c0222,
      upperSum (treeEntries tree) ≤ 23709164178696392 := by
    have hLeft : sourceLeft c0222 = c0223 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0222 = c0224 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (9722307068034872 : ℤ) + 13986857110661520 = 23709164178696392 by decide] using
      (split_upper (enclose := enclose) c0222 (by decide) 9722307068034872 13986857110661520
        (by rw [hLeft]; exact hNode0223)
        (by rw [hRight]; exact hNode0224))
  have hNode0233 : ∃ tree : SourceTree enclose c0233,
      upperSum (treeEntries tree) ≤ 19526864770670802 := by
    have hi : 115 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[115]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0233 19526864770670802 hrow
  have hNode0234 : ∃ tree : SourceTree enclose c0234,
      upperSum (treeEntries tree) ≤ 20244714729581765 := by
    have hi : 116 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[116]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0234 20244714729581765 hrow
  have hNode0232 : ∃ tree : SourceTree enclose c0232,
      upperSum (treeEntries tree) ≤ 39771579500252567 := by
    have hLeft : sourceLeft c0232 = c0233 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0232 = c0234 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (19526864770670802 : ℤ) + 20244714729581765 = 39771579500252567 by decide] using
      (split_upper (enclose := enclose) c0232 (by decide) 19526864770670802 20244714729581765
        (by rw [hLeft]; exact hNode0233)
        (by rw [hRight]; exact hNode0234))
  have hNode0236 : ∃ tree : SourceTree enclose c0236,
      upperSum (treeEntries tree) ≤ 11566938548303949 := by
    have hi : 117 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[117]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0236 11566938548303949 hrow
  have hNode0237 : ∃ tree : SourceTree enclose c0237,
      upperSum (treeEntries tree) ≤ 11989178234908865 := by
    have hi : 118 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[118]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0237 11989178234908865 hrow
  have hNode0235 : ∃ tree : SourceTree enclose c0235,
      upperSum (treeEntries tree) ≤ 23556116783212814 := by
    have hLeft : sourceLeft c0235 = c0236 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0235 = c0237 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (11566938548303949 : ℤ) + 11989178234908865 = 23556116783212814 by decide] using
      (split_upper (enclose := enclose) c0235 (by decide) 11566938548303949 11989178234908865
        (by rw [hLeft]; exact hNode0236)
        (by rw [hRight]; exact hNode0237))
  have hNode0231 : ∃ tree : SourceTree enclose c0231,
      upperSum (treeEntries tree) ≤ 63327696283465381 := by
    have hLeft : sourceLeft c0231 = c0232 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0231 = c0235 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (39771579500252567 : ℤ) + 23556116783212814 = 63327696283465381 by decide] using
      (split_upper (enclose := enclose) c0231 (by decide) 39771579500252567 23556116783212814
        (by rw [hLeft]; exact hNode0232)
        (by rw [hRight]; exact hNode0235))
  have hNode0221 : ∃ tree : SourceTree enclose c0221,
      upperSum (treeEntries tree) ≤ 87036860462161773 := by
    have hLeft : sourceLeft c0221 = c0222 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0221 = c0231 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (23709164178696392 : ℤ) + 63327696283465381 = 87036860462161773 by decide] using
      (split_upper (enclose := enclose) c0221 (by decide) 23709164178696392 63327696283465381
        (by rw [hLeft]; exact hNode0222)
        (by rw [hRight]; exact hNode0231))
  exact hNode0221

private theorem chunk0238 :
    ∃ tree : SourceTree enclose (![157286400000, 157286400000, 31960596480], ![159383552000, 159383552000, 32212254720]),
      upperSum (treeEntries tree) ≤ 93476933835994065 := by
  let c0238 : RawBox := (![157286400000, 157286400000, 31960596480], ![159383552000, 159383552000, 32212254720])
  let c0239 : RawBox := (![157286400000, 157286400000, 31960596480], ![158334976000, 159383552000, 32212254720])
  let c0240 : RawBox := (![157286400000, 157286400000, 31960596480], ![158334976000, 158334976000, 32212254720])
  let c0241 : RawBox := (![157286400000, 158334976000, 31960596480], ![158334976000, 159383552000, 32212254720])
  let c0242 : RawBox := (![157286400000, 158334976000, 31960596480], ![158334976000, 159383552000, 32086425600])
  let c0243 : RawBox := (![157286400000, 158334976000, 31960596480], ![157810688000, 159383552000, 32086425600])
  let c0244 : RawBox := (![157810688000, 158334976000, 31960596480], ![158334976000, 159383552000, 32086425600])
  let c0245 : RawBox := (![157286400000, 158334976000, 32086425600], ![158334976000, 159383552000, 32212254720])
  let c0246 : RawBox := (![157286400000, 158334976000, 32086425600], ![157810688000, 159383552000, 32212254720])
  let c0247 : RawBox := (![157810688000, 158334976000, 32086425600], ![158334976000, 159383552000, 32212254720])
  let c0248 : RawBox := (![158334976000, 157286400000, 31960596480], ![159383552000, 159383552000, 32212254720])
  let c0249 : RawBox := (![158334976000, 157286400000, 31960596480], ![159383552000, 158334976000, 32212254720])
  let c0250 : RawBox := (![158334976000, 157286400000, 31960596480], ![159383552000, 158334976000, 32086425600])
  let c0251 : RawBox := (![158334976000, 157286400000, 32086425600], ![159383552000, 158334976000, 32212254720])
  let c0252 : RawBox := (![158334976000, 158334976000, 31960596480], ![159383552000, 159383552000, 32212254720])
  let c0253 : RawBox := (![158334976000, 158334976000, 31960596480], ![159383552000, 159383552000, 32086425600])
  let c0254 : RawBox := (![158334976000, 158334976000, 32086425600], ![159383552000, 159383552000, 32212254720])
  have hNode0240 : ∃ tree : SourceTree enclose c0240,
      upperSum (treeEntries tree) ≤ 10441797644604896 := by
    have hi : 119 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[119]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0240 10441797644604896 hrow
  have hNode0243 : ∃ tree : SourceTree enclose c0243,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 120 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[120]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0243 0 hrow
  have hNode0244 : ∃ tree : SourceTree enclose c0244,
      upperSum (treeEntries tree) ≤ 7378996872990332 := by
    have hi : 121 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[121]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0244 7378996872990332 hrow
  have hNode0242 : ∃ tree : SourceTree enclose c0242,
      upperSum (treeEntries tree) ≤ 7378996872990332 := by
    have hLeft : sourceLeft c0242 = c0243 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0242 = c0244 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 7378996872990332 = 7378996872990332 by decide] using
      (split_upper (enclose := enclose) c0242 (by decide) 0 7378996872990332
        (by rw [hLeft]; exact hNode0243)
        (by rw [hRight]; exact hNode0244))
  have hNode0246 : ∃ tree : SourceTree enclose c0246,
      upperSum (treeEntries tree) ≤ 0 := by
    have hi : 122 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[122]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0246 0 hrow
  have hNode0247 : ∃ tree : SourceTree enclose c0247,
      upperSum (treeEntries tree) ≤ 7645723949007880 := by
    have hi : 123 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[123]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0247 7645723949007880 hrow
  have hNode0245 : ∃ tree : SourceTree enclose c0245,
      upperSum (treeEntries tree) ≤ 7645723949007880 := by
    have hLeft : sourceLeft c0245 = c0246 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0245 = c0247 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (0 : ℤ) + 7645723949007880 = 7645723949007880 by decide] using
      (split_upper (enclose := enclose) c0245 (by decide) 0 7645723949007880
        (by rw [hLeft]; exact hNode0246)
        (by rw [hRight]; exact hNode0247))
  have hNode0241 : ∃ tree : SourceTree enclose c0241,
      upperSum (treeEntries tree) ≤ 15024720821998212 := by
    have hLeft : sourceLeft c0241 = c0242 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0241 = c0245 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (7378996872990332 : ℤ) + 7645723949007880 = 15024720821998212 by decide] using
      (split_upper (enclose := enclose) c0241 (by decide) 7378996872990332 7645723949007880
        (by rw [hLeft]; exact hNode0242)
        (by rw [hRight]; exact hNode0245))
  have hNode0239 : ∃ tree : SourceTree enclose c0239,
      upperSum (treeEntries tree) ≤ 25466518466603108 := by
    have hLeft : sourceLeft c0239 = c0240 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0239 = c0241 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (10441797644604896 : ℤ) + 15024720821998212 = 25466518466603108 by decide] using
      (split_upper (enclose := enclose) c0239 (by decide) 10441797644604896 15024720821998212
        (by rw [hLeft]; exact hNode0240)
        (by rw [hRight]; exact hNode0241))
  have hNode0250 : ∃ tree : SourceTree enclose c0250,
      upperSum (treeEntries tree) ≤ 20982883981263425 := by
    have hi : 124 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[124]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0250 20982883981263425 hrow
  have hNode0251 : ∃ tree : SourceTree enclose c0251,
      upperSum (treeEntries tree) ≤ 21741316013888973 := by
    have hi : 125 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[125]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0251 21741316013888973 hrow
  have hNode0249 : ∃ tree : SourceTree enclose c0249,
      upperSum (treeEntries tree) ≤ 42724199995152398 := by
    have hLeft : sourceLeft c0249 = c0250 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0249 = c0251 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (20982883981263425 : ℤ) + 21741316013888973 = 42724199995152398 by decide] using
      (split_upper (enclose := enclose) c0249 (by decide) 20982883981263425 21741316013888973
        (by rw [hLeft]; exact hNode0250)
        (by rw [hRight]; exact hNode0251))
  have hNode0253 : ∃ tree : SourceTree enclose c0253,
      upperSum (treeEntries tree) ≤ 12422100758153644 := by
    have hi : 126 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[126]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0253 12422100758153644 hrow
  have hNode0254 : ∃ tree : SourceTree enclose c0254,
      upperSum (treeEntries tree) ≤ 12864114616084915 := by
    have hi : 127 < ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows.length := by decide
    have hrow := ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
      (ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows[127]'hi) (List.getElem_mem hi)
    exact leaf_upper (enclose := enclose) c0254 12864114616084915 hrow
  have hNode0252 : ∃ tree : SourceTree enclose c0252,
      upperSum (treeEntries tree) ≤ 25286215374238559 := by
    have hLeft : sourceLeft c0252 = c0253 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0252 = c0254 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (12422100758153644 : ℤ) + 12864114616084915 = 25286215374238559 by decide] using
      (split_upper (enclose := enclose) c0252 (by decide) 12422100758153644 12864114616084915
        (by rw [hLeft]; exact hNode0253)
        (by rw [hRight]; exact hNode0254))
  have hNode0248 : ∃ tree : SourceTree enclose c0248,
      upperSum (treeEntries tree) ≤ 68010415369390957 := by
    have hLeft : sourceLeft c0248 = c0249 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0248 = c0252 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (42724199995152398 : ℤ) + 25286215374238559 = 68010415369390957 by decide] using
      (split_upper (enclose := enclose) c0248 (by decide) 42724199995152398 25286215374238559
        (by rw [hLeft]; exact hNode0249)
        (by rw [hRight]; exact hNode0252))
  have hNode0238 : ∃ tree : SourceTree enclose c0238,
      upperSum (treeEntries tree) ≤ 93476933835994065 := by
    have hLeft : sourceLeft c0238 = c0239 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0238 = c0248 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (25466518466603108 : ℤ) + 68010415369390957 = 93476933835994065 by decide] using
      (split_upper (enclose := enclose) c0238 (by decide) 25466518466603108 68010415369390957
        (by rw [hLeft]; exact hNode0239)
        (by rw [hRight]; exact hNode0248))
  exact hNode0238

theorem source_tree_upper :
    ∃ tree : SourceTree enclose ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.rootCell,
      upperSum (treeEntries tree) ≤ ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data.candidateUpperSum := by
  let c0000 : RawBox := (![157286400000, 157286400000, 24159191040], ![159383552000, 159383552000, 32212254720])
  let c0001 : RawBox := (![157286400000, 157286400000, 24159191040], ![159383552000, 159383552000, 28185722880])
  let c0002 : RawBox := (![157286400000, 157286400000, 24159191040], ![159383552000, 159383552000, 26172456960])
  let c0015 : RawBox := (![157286400000, 157286400000, 26172456960], ![159383552000, 159383552000, 28185722880])
  let c0016 : RawBox := (![157286400000, 157286400000, 26172456960], ![159383552000, 159383552000, 27179089920])
  let c0035 : RawBox := (![157286400000, 157286400000, 27179089920], ![159383552000, 159383552000, 28185722880])
  let c0066 : RawBox := (![157286400000, 157286400000, 28185722880], ![159383552000, 159383552000, 32212254720])
  let c0067 : RawBox := (![157286400000, 157286400000, 28185722880], ![159383552000, 159383552000, 30198988800])
  let c0068 : RawBox := (![157286400000, 157286400000, 28185722880], ![159383552000, 159383552000, 29192355840])
  let c0069 : RawBox := (![157286400000, 157286400000, 28185722880], ![159383552000, 159383552000, 28689039360])
  let c0084 : RawBox := (![157286400000, 157286400000, 28689039360], ![159383552000, 159383552000, 29192355840])
  let c0101 : RawBox := (![157286400000, 157286400000, 29192355840], ![159383552000, 159383552000, 30198988800])
  let c0102 : RawBox := (![157286400000, 157286400000, 29192355840], ![159383552000, 159383552000, 29695672320])
  let c0121 : RawBox := (![157286400000, 157286400000, 29695672320], ![159383552000, 159383552000, 30198988800])
  let c0140 : RawBox := (![157286400000, 157286400000, 30198988800], ![159383552000, 159383552000, 32212254720])
  let c0141 : RawBox := (![157286400000, 157286400000, 30198988800], ![159383552000, 159383552000, 31205621760])
  let c0142 : RawBox := (![157286400000, 157286400000, 30198988800], ![159383552000, 159383552000, 30702305280])
  let c0165 : RawBox := (![157286400000, 157286400000, 30702305280], ![159383552000, 159383552000, 31205621760])
  let c0188 : RawBox := (![157286400000, 157286400000, 31205621760], ![159383552000, 159383552000, 32212254720])
  let c0189 : RawBox := (![157286400000, 157286400000, 31205621760], ![159383552000, 159383552000, 31708938240])
  let c0220 : RawBox := (![157286400000, 157286400000, 31708938240], ![159383552000, 159383552000, 32212254720])
  let c0221 : RawBox := (![157286400000, 157286400000, 31708938240], ![159383552000, 159383552000, 31960596480])
  let c0238 : RawBox := (![157286400000, 157286400000, 31960596480], ![159383552000, 159383552000, 32212254720])
  have hNode0002 : ∃ tree : SourceTree enclose c0002,
      upperSum (treeEntries tree) ≤ 56836360533877714 := by
    exact chunk0002
  have hNode0016 : ∃ tree : SourceTree enclose c0016,
      upperSum (treeEntries tree) ≤ 73598934761427453 := by
    exact chunk0016
  have hNode0035 : ∃ tree : SourceTree enclose c0035,
      upperSum (treeEntries tree) ≤ 101645669230011204 := by
    exact chunk0035
  have hNode0015 : ∃ tree : SourceTree enclose c0015,
      upperSum (treeEntries tree) ≤ 175244603991438657 := by
    have hLeft : sourceLeft c0015 = c0016 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0015 = c0035 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (73598934761427453 : ℤ) + 101645669230011204 = 175244603991438657 by decide] using
      (split_upper (enclose := enclose) c0015 (by decide) 73598934761427453 101645669230011204
        (by rw [hLeft]; exact hNode0016)
        (by rw [hRight]; exact hNode0035))
  have hNode0001 : ∃ tree : SourceTree enclose c0001,
      upperSum (treeEntries tree) ≤ 232080964525316371 := by
    have hLeft : sourceLeft c0001 = c0002 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0001 = c0015 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (56836360533877714 : ℤ) + 175244603991438657 = 232080964525316371 by decide] using
      (split_upper (enclose := enclose) c0001 (by decide) 56836360533877714 175244603991438657
        (by rw [hLeft]; exact hNode0002)
        (by rw [hRight]; exact hNode0015))
  have hNode0069 : ∃ tree : SourceTree enclose c0069,
      upperSum (treeEntries tree) ≤ 68192751572869650 := by
    exact chunk0069
  have hNode0084 : ∃ tree : SourceTree enclose c0084,
      upperSum (treeEntries tree) ≤ 81751268566800689 := by
    exact chunk0084
  have hNode0068 : ∃ tree : SourceTree enclose c0068,
      upperSum (treeEntries tree) ≤ 149944020139670339 := by
    have hLeft : sourceLeft c0068 = c0069 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0068 = c0084 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (68192751572869650 : ℤ) + 81751268566800689 = 149944020139670339 by decide] using
      (split_upper (enclose := enclose) c0068 (by decide) 68192751572869650 81751268566800689
        (by rw [hLeft]; exact hNode0069)
        (by rw [hRight]; exact hNode0084))
  have hNode0102 : ∃ tree : SourceTree enclose c0102,
      upperSum (treeEntries tree) ≤ 97190759736926919 := by
    exact chunk0102
  have hNode0121 : ∃ tree : SourceTree enclose c0121,
      upperSum (treeEntries tree) ≤ 115097673144524374 := by
    exact chunk0121
  have hNode0101 : ∃ tree : SourceTree enclose c0101,
      upperSum (treeEntries tree) ≤ 212288432881451293 := by
    have hLeft : sourceLeft c0101 = c0102 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0101 = c0121 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (97190759736926919 : ℤ) + 115097673144524374 = 212288432881451293 by decide] using
      (split_upper (enclose := enclose) c0101 (by decide) 97190759736926919 115097673144524374
        (by rw [hLeft]; exact hNode0102)
        (by rw [hRight]; exact hNode0121))
  have hNode0067 : ∃ tree : SourceTree enclose c0067,
      upperSum (treeEntries tree) ≤ 362232453021121632 := by
    have hLeft : sourceLeft c0067 = c0068 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0067 = c0101 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (149944020139670339 : ℤ) + 212288432881451293 = 362232453021121632 by decide] using
      (split_upper (enclose := enclose) c0067 (by decide) 149944020139670339 212288432881451293
        (by rw [hLeft]; exact hNode0068)
        (by rw [hRight]; exact hNode0101))
  have hNode0142 : ∃ tree : SourceTree enclose c0142,
      upperSum (treeEntries tree) ≤ 134094126387649277 := by
    exact chunk0142
  have hNode0165 : ∃ tree : SourceTree enclose c0165,
      upperSum (treeEntries tree) ≤ 156721080787589197 := by
    exact chunk0165
  have hNode0141 : ∃ tree : SourceTree enclose c0141,
      upperSum (treeEntries tree) ≤ 290815207175238474 := by
    have hLeft : sourceLeft c0141 = c0142 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0141 = c0165 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (134094126387649277 : ℤ) + 156721080787589197 = 290815207175238474 by decide] using
      (split_upper (enclose := enclose) c0141 (by decide) 134094126387649277 156721080787589197
        (by rw [hLeft]; exact hNode0142)
        (by rw [hRight]; exact hNode0165))
  have hNode0189 : ∃ tree : SourceTree enclose c0189,
      upperSum (treeEntries tree) ≤ 156957636474822301 := by
    exact chunk0189
  have hNode0221 : ∃ tree : SourceTree enclose c0221,
      upperSum (treeEntries tree) ≤ 87036860462161773 := by
    exact chunk0221
  have hNode0238 : ∃ tree : SourceTree enclose c0238,
      upperSum (treeEntries tree) ≤ 93476933835994065 := by
    exact chunk0238
  have hNode0220 : ∃ tree : SourceTree enclose c0220,
      upperSum (treeEntries tree) ≤ 180513794298155838 := by
    have hLeft : sourceLeft c0220 = c0221 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0220 = c0238 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (87036860462161773 : ℤ) + 93476933835994065 = 180513794298155838 by decide] using
      (split_upper (enclose := enclose) c0220 (by decide) 87036860462161773 93476933835994065
        (by rw [hLeft]; exact hNode0221)
        (by rw [hRight]; exact hNode0238))
  have hNode0188 : ∃ tree : SourceTree enclose c0188,
      upperSum (treeEntries tree) ≤ 337471430772978139 := by
    have hLeft : sourceLeft c0188 = c0189 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0188 = c0220 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (156957636474822301 : ℤ) + 180513794298155838 = 337471430772978139 by decide] using
      (split_upper (enclose := enclose) c0188 (by decide) 156957636474822301 180513794298155838
        (by rw [hLeft]; exact hNode0189)
        (by rw [hRight]; exact hNode0220))
  have hNode0140 : ∃ tree : SourceTree enclose c0140,
      upperSum (treeEntries tree) ≤ 628286637948216613 := by
    have hLeft : sourceLeft c0140 = c0141 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0140 = c0188 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (290815207175238474 : ℤ) + 337471430772978139 = 628286637948216613 by decide] using
      (split_upper (enclose := enclose) c0140 (by decide) 290815207175238474 337471430772978139
        (by rw [hLeft]; exact hNode0141)
        (by rw [hRight]; exact hNode0188))
  have hNode0066 : ∃ tree : SourceTree enclose c0066,
      upperSum (treeEntries tree) ≤ 990519090969338245 := by
    have hLeft : sourceLeft c0066 = c0067 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0066 = c0140 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (362232453021121632 : ℤ) + 628286637948216613 = 990519090969338245 by decide] using
      (split_upper (enclose := enclose) c0066 (by decide) 362232453021121632 628286637948216613
        (by rw [hLeft]; exact hNode0067)
        (by rw [hRight]; exact hNode0140))
  have hNode0000 : ∃ tree : SourceTree enclose c0000,
      upperSum (treeEntries tree) ≤ 1222600055494654616 := by
    have hLeft : sourceLeft c0000 = c0001 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    have hRight : sourceRight c0000 = c0066 := by
      apply Prod.ext <;> apply funext <;>
        exact Fin.cases (by rfl)
          (Fin.cases (by rfl)
            (Fin.cases (by rfl) (fun i : Fin 0 => Fin.elim0 i)))
    simpa only [show (232080964525316371 : ℤ) + 990519090969338245 = 1222600055494654616 by decide] using
      (split_upper (enclose := enclose) c0000 (by decide) 232080964525316371 990519090969338245
        (by rw [hLeft]; exact hNode0001)
        (by rw [hRight]; exact hNode0066))
  exact hNode0000

#print axioms source_tree_upper

end ImbalancedChen.P2OriginalCompactForestSubtree0128
