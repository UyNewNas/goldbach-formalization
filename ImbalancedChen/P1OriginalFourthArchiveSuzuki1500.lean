import ImbalancedChen.P1OriginalFourthArchiveSuzuki
import ImbalancedChen.P1OriginalFourthQ80Prefix1500Blocks

/-! The exact, independently checked 1500-row archive sum supplies the
closed numerator for the genuine buffered Suzuki integral. -/
namespace ImbalancedChen.P1OriginalFourthArchiveSuzuki

noncomputable section
open MeasureTheory
open P2OriginalFourthCapProducerInterface (Point oldCap total)
open P1OriginalFourthArchiveWireSource (originalFourthWireRows)
open P1OriginalFourthArchiveMeasurable (rowSupport)
open P1OriginalFourthRowQ80PrefixLeaves (checked_prefix_units_eq)
open P1OriginalFourthQ80PrefixBlocks (original_first1500_units)

theorem exists_first1500_buffered_archive_suzuki_gain (η : ℝ) (hη : 0 < η) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e < e₀ →
      (3342323542555344579 : ℝ) / 2^80 - η <
        ∫ t in rowSupport (originalFourthWireRows.take 1500), archiveSuzukiKernel e (oldCap t) t := by
  have hn : 1500 ≤ (1500 : ℕ) := le_rfl
  have h := exists_buffered_prefix_floor_gain_suzuki hn η hη
  rw [← checked_prefix_units_eq hn, original_first1500_units] at h
  exact h

theorem exists_first1500_gain_for_legal_suzuki_seeds (η : ℝ) (hη : 0 < η) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 ≤ e → e < e₀ → ∀ seed : Point → ℝ,
      (∀ t ∈ rowSupport (originalFourthWireRows.take 1500),
        seed t ≤ oldCap t ∧ 1 < (seed t - total t) / t 3) →
      IntegrableOn (fun t => archiveSuzukiKernel e (seed t) t)
        (rowSupport (originalFourthWireRows.take 1500)) →
      (3342323542555344579 : ℝ) / 2^80 - η <
        ∫ t in rowSupport (originalFourthWireRows.take 1500), archiveSuzukiKernel e (seed t) t := by
  have hn : 1500 ≤ (1500 : ℕ) := le_rfl
  have h := exists_buffered_prefix_floor_gain_legal_seeds hn η hη
  rw [← checked_prefix_units_eq hn, original_first1500_units] at h
  exact h

end
end ImbalancedChen.P1OriginalFourthArchiveSuzuki
