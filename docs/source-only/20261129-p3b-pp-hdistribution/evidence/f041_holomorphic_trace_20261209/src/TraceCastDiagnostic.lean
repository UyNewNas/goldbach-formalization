import ImbalancedChen.Part3ActualHolomorphicPacketMeasure
import ImbalancedChen.Part3OriginalHolomorphicWeightSum
namespace ImbalancedChen.Part3.M001.F041Drappeau20261203
open Complex
open P3NativePeriod64SamplingSourceOnly (D4)
open P3Period64NativeReconstructionSourceOnly (spectralTest)
open OriginalHolomorphicWeightSum20261112 (basisTerm)
open scoped OriginalHolomorphicPeterssonSpace20261112
#check Int.ofNat_eq_coe
#check Int.ofNat_eq_natCast
#check Int.natCast_natAbs
example (a : ℕ) : Int.ofNat a = (a : ℤ) := by rfl
set_option pp.all true in
example (N : ℕ) [NeZero N] {M : Type*}
 (t : M → ℝ) (RM : Bool → M → ℤ → ℂ) (ell : D4 → ℤ) (Y : ℝ)
 (a n : ℕ) (v : HolomorphicIndex N)
 (h : ((1/(2*Real.pi):ℝ):ℂ) *
   regularAtom (z:=⟨N,NeZero.pos N⟩) t (holomorphicWeight N)
     RM (holomorphicRow N) false ell Y (a : ℤ) n (.inr (.inl v)) =
   basisTerm N n a (spectralTest ell Y) v.1 v.2) :
 ((1/(2*Real.pi):ℝ):ℂ) *
   regularAtom (z:=⟨N,NeZero.pos N⟩) t (holomorphicWeight N)
     RM (holomorphicRow N) false ell Y (Int.ofNat a) n (.inr (.inl v)) =
   basisTerm N n a (spectralTest ell Y) v.1 v.2 := by
  exact h
end ImbalancedChen.Part3.M001.F041Drappeau20261203


