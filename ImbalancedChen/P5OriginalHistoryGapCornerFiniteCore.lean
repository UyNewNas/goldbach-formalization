import ImbalancedChen.P1OriginalPrefixRowDecodeSoundness

/-!
Exact original finite arithmetic extracted verbatim from the existing
source-only P5OriginalHistoryGapCorner.lean; no new mathematical input.
The original dependent source includes uncompiled historical transport,
hence this file is a pure arithmetic staging module for the same obligations.
-/
namespace ImbalancedChen.P5OriginalHistoryGapCornerFiniteCore
open ImbalancedChen.P1OriginalPrefixRowDecodeSoundness
noncomputable section
def gapMerge {α : Type*} [LinearOrder α] (a : Fin 11 → α) : α :=
  max (min (a 0) (a 1))
    (max (min (a 2) (a 3)) (max (min (a 4) (a 5))
      (max (a 6) (max (min (a 7) (a 8)) (min (a 9) (a 10))))))

def rawKeyOrdered (raw : FifthWireRow) : Prop :=
  ∀ j : Fin 4, raw.lo j.succ + 1 ≤ raw.lo j.castSucc

def producerGapPlane400 (raw : FifthWireRow) : Fin 11 → ℤ :=
  let x := raw.lo 0 + 1
  let y := raw.lo 1 + 1
  let z := raw.lo 2 + 1
  ![6400 - 16*x - 32*y - 96*z,
    11400 - 80*x - 32*y - 96*z,
    6400 - 16*x - 16*y - 96*z,
    11400 - 80*x - 80*y - 96*z,
    6400 - 16*x - 16*y - 80*z,
    11400 - 80*x - 80*y - 144*z,
    7650 - 32*x - 32*y - 108*z,
    6400 - 16*x - 32*y - 80*z,
    11400 - 80*x - 32*y - 144*z,
    6400 - 32*x - 16*y - 80*z,
    11400 - 32*x - 80*y - 144*z]

def producerThirdGap400 (raw : FifthWireRow) : ℤ := gapMerge (producerGapPlane400 raw)

end
end ImbalancedChen.P5OriginalHistoryGapCornerFiniteCore