import ImbalancedChen.P5OriginalU5LowerSieveChord

open Set
open ImbalancedChen
open ImbalancedChen.Part5OriginalUpsilon5CausalDictionary

example : ConcaveOn ℝ (Ici 2) thirdTailLowerFactor :=
  concaveOn_normalized_lower_sieve_factor

example {x : Fin 2 → ℝ} (hx : x ∈ triangle) {lo hi s fLo fHi v top : ℝ}
    (hlo : 2 ≤ lo) (hhi : lo < hi) (hs : s ∈ Icc lo hi) (hle : s ≤ argument x)
    (hfl : fLo ≤ thirdTailLowerFactor lo) (hfh : fHi ≤ thirdTailLowerFactor hi)
    (hv : 0 ≤ v) (hfloor : v ≤ adoptedH248Floor (argument x)) (hTop : residual x ≤ top) :
    (4 / a) * (fLo + (s - lo) / (hi - lo) * (fHi - fLo)) + 4 * v / top ≤
      canonicalKernel adoptedH248Floor x :=
  adopted_kernel_ge_of_lower_sieve_chord hx hlo hhi hs hle hfl hfh hv hfloor hTop

#print axioms concaveOn_normalized_lower_sieve_factor
#print axioms adopted_kernel_ge_of_lower_sieve_chord
