import ImbalancedChen.P5OriginalLowerGainThirdEvaluation
import ImbalancedChen.ActualThirdOriginalStoredNodeQueryLookup
import ImbalancedChen.Certificates.OriginalNodeArraysV1.Block00FullCheck

/-! Four actual constant-core slabs, clipped to the first checked Q112 block.
Their endpoint queries, directed Q160 credits and disjointness are checked by
the kernel before the sum is applied to the original second-start integral. -/

namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

open Set OriginalU2CoupledRecurrenceSourceOnly
open OriginalU2StoredNodeBlockDataSourceOnly (block00 window00)
open OriginalU2StoredNodeBlockCheckerSourceOnly
open OriginalU2StoredNodeBlock00FullSourceOnly (block00_all_pages_checked)
open OriginalU2StoredQueryLookupSourceOnly (checked_reader_prefix_eq_original)
open P2OriginalLowerCompactStartCapConstructor (CompactStart startCutoff)
open scoped BigOperators

private noncomputable def block00Reader : ℕ → OriginalNode :=
  assembledRead (window00 (fun _ => block00))

private theorem block00Reader_eq_original {i : ℕ} (hi : i ≤ 36864) :
    block00Reader i = originalFinalNodes i := by
  apply checked_reader_prefix_eq_original block00Reader
    (fun j hj => readCheckPrefix_sound (assembledRead_prefix_checked _) hj)
    (show 36864 ≤ 196608 by decide) _ hi
  intro j hj hj'
  let k := j - 32769
  have hk : k < 4096 := by dsimp [k]; omega
  have he : 32769 + k = j := by dsimp [k]; omega
  have h := readCheckBlock_sound (block00_all_pages_checked (fun _ => block00)) hk
  simpa only [he, block00Reader] using h

private def checkedRows : Fin 4 → LowerGainThreeRow :=
  ![{ xl := 683/4500, xr := 19/125, yl := 121/900, yr := 323/2400,
      l := 1066496/8294175, r := 121/900, a := 5183/9000, b := 0,
      diagonal := false, mask := some {0} },
    { xl := 683/4500, xr := 911/6000, yl := 323/2400, yr := 1939/14400,
      l := 5334272/41470875, r := 323/2400, a := 5183/9000, b := 0,
      diagonal := false, mask := some {0} },
    { xl := 91/600, xr := 683/4500, yl := 323/2400, yr := 1939/14400,
      l := 5334272/41470875, r := 323/2400, a := 691/1200, b := 0,
      diagonal := false, mask := some {0} },
    { xl := 341/2250, xr := 683/4500, yl := 121/900, yr := 323/2400,
      l := 1778176/13823625, r := 121/900, a := 2591/4500, b := 0,
      diagonal := false, mask := some {0} }]

private def checkedCredits : Fin 4 → ℤ :=
  ![356402070987864916707190001931265110166487,
    45852523779671795736264604668911058768877,
    91171137643375881648858163725548270125507,
    351160211611630113095135313019559230038323]

private instance (d e : LowerGainThreeRow) : Decidable (d.Separate e) := by
  unfold LowerGainThreeRow.Separate
  infer_instance

theorem lowerGainFullThreeIntegral_second_block00_credit (S : CompactStart)
    (hstart : S.start = .second) :
    (844585944022542707187448083345283669099194 : ℝ) / 2 ^ 160 ≤
      lowerGainFullThreeIntegral S := by
  have hg (i : Fin 4) : (checkedRows i).geometryCheck (startCutoff S.start) = true := by
    rw [hstart]
    fin_cases i <;> decide +kernel
  have hi (i : Fin 4) : (checkedRows i).readThrough ≤ 36864 := by
    fin_cases i <;> decide +kernel
  have hc (i : Fin 4) : (checkedRows i).creditCheck block00Reader (checkedCredits i) = true := by
    fin_cases i <;> decide +kernel
  have hs : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).Pairwise
      (fun i j => (checkedRows i).Separate (checkedRows j)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> first | contradiction | decide +kernel
  have h := LowerGainThreeRow.sum_checked_credit_le S (Finset.univ : Finset (Fin 4))
    checkedRows checkedCredits block00Reader (fun i _ => hg i)
    (fun i _ _ hj => block00Reader_eq_original (hj.trans (hi i))) (fun i _ => hc i) hs
  norm_num [Fin.sum_univ_succ, checkedCredits] at h ⊢
  exact h

end ImbalancedChen.P5OriginalRestoreThirdEnvelope
