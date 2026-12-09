import ImbalancedChen.P3BActualFarLowBetaMiddlePool
import ImbalancedChen.P3BM001ActualFilteredBDH

namespace ImbalancedChen.P3BActualTaggedSmoothRemainder
noncomputable section
open Classical Finset Filter Part3 Part3.M001
open scoped BigOperators Topology
open P3BActualMediumFamily

/-- Internal centered-divisor endpoint, not the primitive conductor cutoff. -/
def middleDivisorCutoff (N : ℕ) (ζ κ : ℝ) : ℕ :=
  ⌊(N:ℝ)^(ζ/(1+κ))⌋₊

/-- Instantiate the original filtered BDH on each actual owner at a
common internal endpoint. Constants precede N, row, owner and cofactor. -/
theorem eventually_owner_middleBDH
    (K : ℕ) (hK : 2 ≤ K) {b trim width ζ κ : ℝ}
    (hwidth : 0 < width) (hζ : 0 < ζ) (hζmax : ζ ≤ 1/1000)
    (hκ : 0 < κ) (hgap : 1/(1+κ) < 1-trim-width)
    (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (s : Row K b trim width ζ), s.N = N →
      ∀ owner ∈ s.ownerBank,
        let d := s.ownerAtom owner
        let H := middleDivisorCutoff N ζ κ
        1 ≤ H ∧ (H:ℝ) ≤ d.V ∧ 1 ≤ d.V ∧
        ∀ k : ℕ, 0 < k →
          (∑ e ∈ Icc 1 H, centeredEnergy d.alphaCarrier d.alpha e k) ≤
            C*(k.divisors.card:ℝ)^2*d.U^2/(Real.log d.scale)^A := by
  obtain ⟨N₀,_,hSrc⟩ := exists_actual_medium_family_nonmodulus_licences K hK
    (b:=b) hwidth hκ hζ hgap
  obtain ⟨N₁,C,hC,hBDH⟩ := actualMediumRows_filteredBDH K hK
    (beta:=b) (kappa:=trim) (width:=width) (kap:=κ) (zeta:=ζ) (sigma:=3*ζ)
    hwidth hκ hζ hgap (by positivity) 0 A
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop N₁,
    eventually_ge_atTop (2:ℕ)] with N hN₀ hN₁ hN
  intro s hs owner ho
  let d := s.ownerAtom owner
  let H := middleDivisorCutoff N ζ κ
  obtain ⟨u,huN,hu⟩ := s.ownerAtom_in_family ho
  have huN' := huN.trans hs
  let i : {s : Row K b trim width ζ // N₀ ≤ s.N} := ⟨u,huN'.symm ▸ hN₀⟩
  obtain ⟨hU,hV,_,_,hMove,hUlow,hUhigh,_,_,_⟩ := hSrc i
  change 1 ≤ u.atom.U at hU
  change 1 ≤ u.atom.V at hV
  change (u.atom.residue.natAbs:ℝ) ≤ u.atom.scale^(1+κ) at hMove
  change u.atom.scale^(2*ζ) ≤ u.atom.U at hUlow
  change u.atom.U ≤ u.atom.scale^(1/3+ζ/2) at hUhigh
  rw [u.atom_residue,Int.natAbs_natCast,huN',hu] at hMove
  rw [hu] at hU hV hUlow hUhigh
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0:ℝ) < N := by positivity
  have hx : 1 ≤ d.scale := one_le_mul_of_one_le_of_one_le hU hV
  have hxpos : 0 < d.scale := zero_lt_one.trans_le hx
  have ha : 0 < ζ/(1+κ) := by positivity
  have hH : 1 ≤ H := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hN1 ha.le)
  have hHr : (H:ℝ) ≤ (N:ℝ)^(ζ/(1+κ)) := Nat.floor_le (by positivity)
  have hpow := Real.rpow_le_rpow hNpos.le hMove ha.le
  rw [← Real.rpow_mul hxpos.le,show (1+κ)*(ζ/(1+κ))=ζ by field_simp] at hpow
  have hmargin : (H:ℝ) ≤ d.U*d.scale^(-(3*ζ)/3) := by
    calc
      _ ≤ d.scale^ζ := hHr.trans hpow
      _ = d.scale^(2*ζ)*d.scale^(-ζ) := by
        rw [←Real.rpow_add hxpos]; congr 1; ring
      _ ≤ _ := by
        rw [show -(3*ζ)/3 = -ζ by ring]
        exact mul_le_mul_of_nonneg_right hUlow (by positivity)
  have hHV : (H:ℝ) ≤ d.V := by
    obtain ⟨_,hVlow⟩ := medium_lengths_lower d hNpos hU hV hκ hζ hζmax hMove hUlow hUhigh
    exact hHr.trans ((Real.rpow_le_rpow_of_exponent_le hN1
      (div_le_div_of_nonneg_right (by linarith only [hζ]) (by positivity : 0 ≤ 1+κ))).trans hVlow)
  change 1 ≤ H ∧ (H:ℝ) ≤ d.V ∧ 1 ≤ d.V ∧ _
  refine ⟨hH,hHV,hV,?_⟩
  intro k hk
  have h := hBDH u (huN'.symm ▸ hN₁) k (H:ℝ) hk (by exact_mod_cast hH)
    (by rw [hu]; exact hmargin)
  rw [hu] at h
  simp only [Real.rpow_zero,one_mul] at h
  have hfloor : H ≤ ⌊8*(H:ℝ)⌋₊ := Nat.le_floor (by linarith only [Nat.cast_nonneg (α:=ℝ) H] : (H:ℝ) ≤ 8*(H:ℝ))
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hfloor)
    (fun e _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans h

end
end ImbalancedChen.P3BActualTaggedSmoothRemainder
