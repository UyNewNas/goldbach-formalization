import ImbalancedChen.P3BActualTaggedRawSquareWitness

namespace ImbalancedChen.P3BActualTaggedRegularSum
noncomputable section
open Classical Finset
open P4AUpperTaggedParityCompiler P3BActualTaggedHighRank P3BActualTaggedGroupTensor
open private primeLabel_nonneg from ImbalancedChen.P3BActualTaggedGroupTensor

/-- Transport the original retained witness's full squares to the actual
integer endpoints of its high-cell word, with the original mesh reserve. -/
theorem highCell_full_endpoint_squares {N cap : ℕ} (hN : 2 ≤ N)
    {w z tau lam theta : ℝ} (ht : 0 < tau) (hlam : 0 < lam)
    {keep : List ℕ → Bool} {tag : ℕ → List Bool} {key : Key}
    (hk : key ∈ highCells keep tag N cap w z tau)
    (hguard : ∀ pre, keep pre = true → ordinaryRosserPrefixAdmissible false ((N : ℝ)^lam) pre)
    (hbudget : lam + tau * ((key.2.length : ℝ) + 1) ≤ theta) :
    actualDwellSupport ((N : ℝ)^theta) ((word key).map (actualPrimeFineLabelIntegerUpper N tau)) := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 := zero_lt_one.trans hn
  obtain ⟨e,he,hkey,_⟩ := high_cell_upper_endpoint hN ht hk
  obtain ⟨ps,hprod,hsub,hfull⟩ := rawSupport_full_square_witness N cap w z ((N : ℝ)^lam) keep
    (Real.one_lt_rpow hn hlam) hguard he
  have hp (p : ℕ) (hm : p ∈ ps) : p.Prime := mem_roughPrimeUniverse_prime (hsub.subset hm)
  have hs := (roughPrimeUniverse_pairwise_gt N cap w z).sublist hsub
  have hcanon : ps = e.primeFactorsList.reverse :=
    ((Nat.primeFactorsList_unique hprod hp).trans (List.reverse_perm e.primeFactorsList).symm).eq_of_pairwise'
      (hs.imp fun h => h.le) (Nat.primeFactorsList_sorted e).reverse.pairwise
  have hword : word key = ps.map (fun p => (primeLabel N tau p).toNat) := by
    rw [← hkey,hcanon]
    simp [word,label,primeWordLabel,P2LowerFiniteCellRounding.label,List.map_map,Function.comp_def]
  have hlen : ps.length = key.2.length := by
    have h := congrArg List.length hword
    simpa only [word,List.length_map] using h.symm
  let upper := fun p : ℕ => actualPrimeFineLabelIntegerUpper N tau (primeLabel N tau p).toNat
  have hsize (p : ℕ) (hm : p ∈ ps) : (upper p : ℝ) ≤ (N : ℝ)^tau * p := by
    have hcast : ((primeLabel N tau p).toNat : ℝ) = (primeLabel N tau p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (primeLabel_nonneg (by omega : 1 < N) (hp p hm) ht)
    have hlo := (P2LowerFiniteCellRounding.primeLabel_halfopen N ht p).1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hp p hm).pos
    have hpow : (N : ℝ)^(Real.log (p : ℝ) / Real.log (N : ℝ)) = p := by
      rw [Real.rpow_def_of_pos hn0,mul_div_cancel₀ _ (Real.log_pos hn).ne',Real.exp_log hp0]
    calc
      _ ≤ (N : ℝ)^(tau * (((primeLabel N tau p).toNat : ℝ)+1)) := actualPrimeFineLabelIntegerUpper_le_power _ _ _
      _ ≤ (N : ℝ)^(tau + Real.log (p : ℝ)/Real.log (N : ℝ)) := by
        rw [hcast]
        exact Real.rpow_le_rpow_of_exponent_le hn.le (by linarith only [hlo])
      _ = _ := by rw [Real.rpow_add hn0,hpow]
  have h := actualDwellSupport_upper_inflation (R := key.2.length) (lam0 := lam) (lam1 := theta)
    hn ht.le id upper ps hlen.le hsize (by simpa using hfull) hbudget
  rw [hword,List.map_map]
  exact h

end
end ImbalancedChen.P3BActualTaggedRegularSum
