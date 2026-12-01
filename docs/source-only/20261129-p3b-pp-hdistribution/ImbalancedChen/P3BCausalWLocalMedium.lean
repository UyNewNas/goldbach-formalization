import ImbalancedChen.P3BActualMediumModulusMargins
import ImbalancedChen.Part3ActualWSmallThirdAttachment

/-! F038: the actual attached W endpoints are measured at N. Use the
complete selected/complementary product x=U*V and preserve the literal
residue N, rather than resetting the residue exponent to one.
No new allocator or medium distribution premise is introduced. -/
namespace ImbalancedChen.P3BCausalTailBV
noncomputable section
open Part3 Filter
open Part3.ActualWSameKeyMonomials
open P3BActualMediumModulusMargins
open scoped Topology

/-- The actual medium length determines the old W allocation capacity.
A fixed chart constant is absorbed before any row or modulus is chosen. -/
theorem eventually_W_capacity_of_local_window {C zeta : ℝ}
    (hC : 0<C) (hz : 0<zeta) (hz' : zeta≤1/3) :
    ∀ᶠ N : ℕ in atTop, ∀ x U : ℝ, 1<x → x≤C*(N:ℝ) →
      x^(2*zeta)≤U → U≤x^(1/3+zeta/2) →
      let A := U/x^zeta
      1≤A ∧ A≤(N:ℝ)^(1/3:ℝ) ∧ U=A*x^zeta := by
  let g : ℝ := 1/3-zeta/2
  have hg : 0≤g := by dsimp [g]; linarith
  have hlarge : ∀ᶠ N : ℕ in atTop, C^g≤(N:ℝ)^(zeta/2) :=
    ((tendsto_rpow_atTop (half_pos hz)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hlarge,eventually_ge_atTop (2:ℕ)] with N hN hn
  intro x U hx hX hUlow hUhi
  dsimp only
  have hx0 := zero_lt_one.trans hx
  have hN0 : (0:ℝ)<N := by positivity
  have hp : 0<x^zeta := Real.rpow_pos_of_pos hx0 _
  refine ⟨(le_div_iff₀ hp).mpr (by
    rw [one_mul]
    exact (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)).trans hUlow),?_,?_⟩
  · calc
      U/x^zeta ≤ x^(1/3+zeta/2)/x^zeta := div_le_div_of_nonneg_right hUhi hp.le
      _ = x^g := by rw [← Real.rpow_sub hx0]; congr 1; unfold g; ring
      _ ≤ (C*(N:ℝ))^g := Real.rpow_le_rpow hx0.le hX hg
      _ = C^g*(N:ℝ)^g := Real.mul_rpow hC.le hN0.le
      _ ≤ (N:ℝ)^(zeta/2)*(N:ℝ)^g := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (N:ℝ)^(1/3:ℝ) := by rw [←Real.rpow_add hN0]; congr 1; unfold g; ring
  · field_simp [hp.ne']

/-- Pay the original three attached W monomials at the actual complete
scale. The exponent alpha_src is EXACTLY log N / log x. In particular
the spectral numerator remains N^(7/32), even for a moving local row.
The stronger physical W slack pays the four strict F038 ranges. -/
theorem W_local_medium_four_ranges (d : MediumAtom) (N : ℕ)
    {delta zeta kap A a b c : ℝ}
    (hN : 1<N) (hx : 1<d.scale) (hz : 0<zeta)
    (hdelta : 2*zeta≤delta) (hdelta' : delta≤1/16)
    (hk0 : 0≤kap) (hk : kap≤zeta/200000)
    (hres : d.residue.natAbs=N)
    (hNcap : (N:ℝ)≤d.scale^(1+kap))
    (hU : 1≤d.U) (hQ1 : 1≤d.Q1) (hQ2 : 1≤d.Q2) (hQ3 : 1≤d.Q3)
    (hA : 0<A) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hAU : d.U=A*d.scale^zeta) (hfirst : a≤A)
    (hmono : Monomials (N:ℝ) delta A a b c)
    (hE1 : d.Q1≤a*d.scale^(zeta/32))
    (hE2 : d.Q2≤b*d.scale^(zeta/32))
    (hE3 : d.Q3≤c*d.scale^(zeta/32)) :
    let sigma := zeta/2000
    d.Q1<d.U*d.scale^(-sigma) ∧
    d.U^2*d.Q2*d.Q3^2<d.scale^(1-8*sigma) ∧
    (d.residue.natAbs:ℝ)^(7/32:ℝ)*d.U*d.Q1*d.Q2^5*d.Q3^2<
      d.scale^(2-15*sigma) ∧
    d.U^(1+2*(7/32:ℝ))*d.Q1*d.Q2^(5-2*(7/32:ℝ))*d.Q3^(2+2*(7/32:ℝ))<
      d.scale^(2-15*sigma) := by
  let alpha := Real.log (N:ℝ)/Real.log d.scale
  have hn : (0:ℝ)<N := by positivity
  have hx0 := zero_lt_one.trans hx
  have halpha : alpha≤1+kap := by
    apply (div_le_iff₀ (Real.log_pos hx)).mpr
    have hh := Real.log_le_log hn hNcap
    rwa [Real.log_rpow hx0] at hh
  have hNexact : (N:ℝ)=d.scale^alpha := by
    have hh := ActualCompactInitialSupport.physical_power_eq_local hn hx 1
    simpa only [Real.rpow_one,mul_one] using hh
  have hd0 : 0≤delta := by linarith
  have hkd : 0≤kap*delta := mul_nonneg hk0 hd0
  have h1 : alpha*(1-4*delta)≤1-3*zeta :=
    (mul_le_mul_of_nonneg_right halpha (by linarith)).trans (by nlinarith only [hdelta,hk,hkd,hz])
  have h2 : alpha*(2-4*delta)≤2-3*zeta :=
    (mul_le_mul_of_nonneg_right halpha (by linarith)).trans (by nlinarith only [hdelta,hk,hkd,hz])
  have h3 : alpha*(2-39*delta/8)≤2-2*zeta :=
    (mul_le_mul_of_nonneg_right halpha (by linarith)).trans (by nlinarith only [hdelta,hk,hkd,hz])
  obtain ⟨hm1,hm2,hm3⟩ := (show LocalMonomials (N:ℝ) d.scale delta A a b c from
    transport hn hx hmono)
  have hr : (0:ℝ)<d.residue.natAbs := by rw [hres]; exact hn
  have hr' : (d.residue.natAbs:ℝ)≤d.scale^alpha := by rw [hres,←hNexact]
  exact medium_four_ranges_of_endpoint_monomials d hx hz le_rfl hU hQ1 hQ2 hQ3
    hr hr' hA ha hb hc hAU hfirst
    (hm1.trans (Real.rpow_le_rpow_of_exponent_le hx.le h1))
    (by
      rw [show 7*alpha/32=alpha*(7/32:ℝ) by ring]
      exact hm2.trans (Real.rpow_le_rpow_of_exponent_le hx.le h2))
    (hm3.trans (Real.rpow_le_rpow_of_exponent_le hx.le h3)) hE1 hE2 hE3

end
end ImbalancedChen.P3BCausalTailBV

namespace ImbalancedChen.Part3.ActualWSmallThirdAttachment
noncomputable section
open Filter P3BCausalTailBV
open scoped Topology Classical
open ActualWThreeCapacityRun ActualWResidualCompletion ActualWFineWordAdapter
open ActualWCloseFullRepair ActualWCloseSameKeyMonomials ActualWSameKeyMonomials
open ActualAttachedRoughFrontier VariableEnvelope

/-- For each occupied box of the actual fixed W row-4 assignment (either
close or gap), the same attached small factor and the same complete
convolution scale pay all four F038 ranges. The capacity is chosen from
the local medium length, uniformly before the row and its modulus. -/
theorem eventually_actual_row4_occupied_box_ranges
    (e h sigma epsilon zeta kap C : ℝ)
    (he0 : 0 < e) (he : e ≤ 1 / 384)
    (hz : 0 < zeta) (hz' : 2*zeta ≤ e/128)
    (hk0 : 0 ≤ kap) (hk : kap ≤ zeta/200000)
    (hC : 0 < C) :
    ∀ᶠ N : ℕ in atTop, ∀ (d : MediumAtom),
      1 < d.scale → d.scale ≤ C*(N:ℝ) →
      d.scale^(2*zeta) ≤ d.U → d.U ≤ d.scale^(1/3+zeta/2) →
      d.residue.natAbs = N → (N:ℝ) ≤ d.scale^(1+kap) →
      1 ≤ d.Q1 → 1 ≤ d.Q2 → 1 ≤ d.Q3 →
      ∀ (m cap k : ℕ) (hk' : 3 ≤ k) (w z : ℝ) (weight : ℕ → ℝ)
        (state : FirstExitDepthState ℕ),
      state ∈ firstExitDepthFrontier k
        (actualExtendedThirdCompactUpperPolicy e h m N) weight [] true 1
        (roughPrimeUniverse N cap w z) →
      0 ≤ sigma → sigma ≤ e/64 → sigma*(k+1) ≤ e/2 →
      epsilon ≤ e/128 → actualExtendedThirdDyadicStep m ≤ e/32 →
      ∀ (j : ActualExtendedThirdDyadicLabel m), j ∈ actualExtendedThirdCompactCells e h m →
      primeHistoryLogCoordinates (N:ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
        actualExtendedThirdOwnedCell m j →
      actualExtendedThirdDyadicHi m j 0 ≤ mu-4*e →
      ∀ (t : Fin 3 → ℝ), t ∈ actualExtendedThirdPhysicalCell m j →
      actualExtendedThirdLeastWinningIndex e m j = 4 →
      ∀ (p labels : Fin 3 → ℕ) (primeTail labelTail : List ℕ),
      state.selectedPrefix.reverse = p 0 :: p 1 :: p 2 :: primeTail →
      state.selectedPrefix.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma)
        (labels 0 :: labels 1 :: labels 2 :: labelTail) →
      ∀ (small : ℕ), 0 < small → (small:ℝ) ≤ (N:ℝ)^epsilon →
      let A := d.U/d.scale^zeta
      let out := row4Slots N e sigma m j t A labels labelTail
      ∀ ps ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma)
        (labels 0 :: labels 1 :: labels 2 :: labelTail),
        ∃ ls ms rs,
          ls ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma) out.left ∧
          ms ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma) out.middle ∧
          rs ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma) out.right ∧
          ls.prod * ms.prod * (small * rs.prod) = small * ps.prod ∧
          (ls.prod ∈ factorCarrier d.Q1 → ms.prod ∈ factorCarrier d.Q2 →
            small * rs.prod ∈ factorCarrier d.Q3 →
            d.Q1 < d.U*d.scale^(-(zeta/2000)) ∧
            d.U^2*d.Q2*d.Q3^2 < d.scale^(1-8*(zeta/2000)) ∧
            (d.residue.natAbs:ℝ)^(7/32:ℝ)*d.U*d.Q1*d.Q2^5*d.Q3^2 <
              d.scale^(2-15*(zeta/2000)) ∧
            d.U^(1+2*(7/32:ℝ))*d.Q1*d.Q2^(5-2*(7/32:ℝ))*d.Q3^(2+2*(7/32:ℝ)) <
              d.scale^(2-15*(zeta/2000))) := by
  filter_upwards [eventually_W_capacity_of_local_window hC hz (by linarith),
    eventually_ge_atTop (2:ℕ)] with N hcapacity hN
  intro d hx hX hUlo hUhi hres hNcap hQ1 hQ2 hQ3
  intro m cap k hk' w z weight state hstate hsigma0 hsigma hwidth heps hmesh
  intro j hj howned hfull t ht hwinner p labels primeTail labelTail hshape hatom small hsmall hsmallSize
  intro A out ps hps
  obtain ⟨hA,hAupper,hAU⟩ := hcapacity d.scale d.U hx hX hUlo hUhi
  obtain ⟨_,_,hwhole⟩ := actual_row4_atom_small_attachment
    e h sigma epsilon m N cap k hk' w z weight state hstate hN he0 he
    hsigma0 hsigma hwidth heps hmesh hj howned hfull ht hwinner p labels primeTail labelTail
    hshape hatom A hA hAupper small hsmall hsmallSize
  obtain ⟨ls,ms,rs,hls,hms,hrs,hprod,hleft,hmono,_⟩ := hwhole ps hps
  refine ⟨ls,ms,rs,hls,hms,hrs,hprod,?_⟩
  intro hq1 hq2 hq3
  have hle {Q : ℝ} {q : ℕ} (hq : q ∈ factorCarrier Q) : Q ≤ (q:ℝ) := by
    have hh := (Finset.mem_Icc.mp hq).1
    exact (Nat.le_ceil Q).trans (by exact_mod_cast hh)
  have ha := hle hq1
  have hb := hle hq2
  have hc := hle hq3
  have hpow : 1 ≤ d.scale^(zeta/32) :=
    Real.one_le_rpow hx.le (by positivity)
  have hU : 1 ≤ d.U :=
    (Real.one_le_rpow hx.le (by positivity : 0 ≤ 2*zeta)).trans hUlo
  have hN' : 1 < N := by omega
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hE {Q a : ℝ} (hQ : 1 ≤ Q) (hQa : Q ≤ a) : Q ≤ a*d.scale^(zeta/32) :=
    hQa.trans (le_mul_of_one_le_right (zero_le_one.trans (hQ.trans hQa)) hpow)
  exact W_local_medium_four_ranges d N hN' hx hz hz' (by linarith)
    hk0 hk hres hNcap hU hQ1 hQ2 hQ3 hApos
    (zero_lt_one.trans_le (hQ1.trans ha)) (zero_lt_one.trans_le (hQ2.trans hb))
    (zero_lt_one.trans_le (hQ3.trans hc)) hAU hleft hmono
    (hE hQ1 ha) (hE hQ2 hb) (hE hQ3 hc)

end
end ImbalancedChen.Part3.ActualWSmallThirdAttachment

namespace ImbalancedChen.Part3.ActualWSmallThirdAttachment
noncomputable section
open scoped Classical BigOperators
open ActualWThreeCapacityRun ActualWResidualCompletion ActualWFineWordAdapter
open ActualWCloseFullRepair ActualWCloseSameKeyMonomials ActualWSameKeyMonomials
open ActualAttachedRoughFrontier VariableEnvelope

/-- The literal W program permutes the whole fine-label word, not an
arithmetic decision fibre. This supplies the permutation needed by the
original coefficient identity in BOTH execution branches. -/
theorem actual_row4_slots_perm
    (e h sigma : ℝ) (m N cap k : ℕ) (hk : 3 ≤ k) (w z : ℝ) (weight : ℕ → ℝ)
    (state : FirstExitDepthState ℕ)
    (hstate : state ∈ firstExitDepthFrontier k
      (actualExtendedThirdCompactUpperPolicy e h m N) weight [] true 1
      (roughPrimeUniverse N cap w z))
    (hN : 2 ≤ N) (he0 : 0 < e) (he : e ≤ 1 / 384)
    (hsigma0 : 0 ≤ sigma) (hsigma : sigma ≤ e / 64)
    (hwidth : sigma * (k + 1) ≤ e / 2)
    (hmesh : actualExtendedThirdDyadicStep m ≤ e / 32)
    {j : ActualExtendedThirdDyadicLabel m} (hj : j ∈ actualExtendedThirdCompactCells e h m)
    (howned : primeHistoryLogCoordinates (N : ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
      actualExtendedThirdOwnedCell m j)
    (hfull : actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e)
    {t : Fin 3 → ℝ} (ht : t ∈ actualExtendedThirdPhysicalCell m j)
    (hwinner : actualExtendedThirdLeastWinningIndex e m j = 4)
    (p labels : Fin 3 → ℕ) (primeTail labelTail : List ℕ)
    (hshape : state.selectedPrefix.reverse = p 0 :: p 1 :: p 2 :: primeTail)
    (hatom : state.selectedPrefix.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma)
      (labels 0 :: labels 1 :: labels 2 :: labelTail))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ)) :
    (flatten (row4Slots N e sigma m j t A labels labelTail)).Perm
      (labels 0 :: labels 1 :: labels 2 :: labelTail) := by
  by_cases hclose : wInner (t 0) (t 1) (t 2) - v (t 0) ≤ e / 4
  · have hh := actual_W_close_complete_atom
      e h sigma m N cap k hk w z weight state hstate hN he0 he hsigma0 hsigma hwidth hmesh
      hj howned hfull ht hwinner hclose p primeTail hshape (labels 0)
      (labels 1 :: labels 2 :: labelTail) hatom A hA hAupper
    simpa only [row4Slots, if_pos hclose] using hh.2.1
  · have hh := ActualWFineKeyInitialization.actual_W_gap_frozen_atom
      e h sigma m N cap k hk w z weight state hstate hN he0 he hsigma0 hsigma hwidth hmesh
      hj howned hfull ht hwinner (lt_of_not_ge hclose) p labels primeTail labelTail hshape hatom A hA hAupper
    simpa only [row4Slots, if_neg hclose] using hh.1

/-- Exact signed regrouping on the SAME literal W slot lists. Preserve
the original sorted fine-word factorial, full attached Moebius factor,
and physical coprimality mask. For a fixed actual small factor, the three
group coefficients use total slot factorials rather than repeated-label
factorials; the compensating external scalar is exact. -/
theorem actual_row4_signed_coprime_tensor
    (e h sigma : ℝ) (m N cap k : ℕ) (hk : 3 ≤ k) (w z : ℝ) (weight : ℕ → ℝ)
    (state : FirstExitDepthState ℕ)
    (hstate : state ∈ firstExitDepthFrontier k
      (actualExtendedThirdCompactUpperPolicy e h m N) weight [] true 1
      (roughPrimeUniverse N cap w z))
    (hN : 2 ≤ N) (he0 : 0 < e) (he : e ≤ 1 / 384)
    (hsigma0 : 0 ≤ sigma) (hsigma : sigma ≤ e / 64)
    (hwidth : sigma * (k + 1) ≤ e / 2)
    (hmesh : actualExtendedThirdDyadicStep m ≤ e / 32)
    {j : ActualExtendedThirdDyadicLabel m} (hj : j ∈ actualExtendedThirdCompactCells e h m)
    (howned : primeHistoryLogCoordinates (N : ℝ) 3 (rosserAncestor 3 state.selectedPrefix) ∈
      actualExtendedThirdOwnedCell m j)
    (hfull : actualExtendedThirdDyadicHi m j 0 ≤ mu - 4 * e)
    {t : Fin 3 → ℝ} (ht : t ∈ actualExtendedThirdPhysicalCell m j)
    (hwinner : actualExtendedThirdLeastWinningIndex e m j = 4)
    (p labels : Fin 3 → ℕ) (primeTail labelTail : List ℕ)
    (hshape : state.selectedPrefix.reverse = p 0 :: p 1 :: p 2 :: primeTail)
    (hatom : state.selectedPrefix.reverse ∈ actualPrimeSlotBox (actualPrimeFineLabelFinset N sigma)
      (labels 0 :: labels 1 :: labels 2 :: labelTail))
    (A : ℝ) (hA : 1 ≤ A) (hAupper : A ≤ (N : ℝ) ^ (1 / 3 : ℝ))
    (horder : (labels 0 :: labels 1 :: labels 2 :: labelTail).Pairwise (· ≥ ·))
    (small : ℕ) (hsmall : small ∈ actualSmallRosserSupport N cap w)
    (c : ℝ) (H : ℕ → ℝ) :
    let input := labels 0 :: labels 1 :: labels 2 :: labelTail
    let B := actualPrimeFineLabelFinset N sigma
    let out := row4Slots N e sigma m j t A labels labelTail
    let gamma := fun (word : List ℕ) (n : ℕ) =>
      if Nat.Coprime n N then
        actualNormalizedPrimeTupleCoefficient (actualPrimeSlotBox B word) word.length n
      else 0
    let S := (c / (actualPrimeFineWordMultiplicity input : ℝ)) *
      (out.left.length.factorial : ℝ) * (out.middle.length.factorial : ℝ) *
      (out.right.length.factorial : ℝ)
    (c * ∑ n ∈ ((actualPrimeSlotBox B input).filter List.SortedGT).image List.prod,
      (ArithmeticFunction.moebius (small * n) : ℝ) *
        (if Nat.Coprime (small * n) N then H (small * n) else 0)) =
      ∑ a ∈ (actualPrimeSlotBox B out.left).image List.prod,
      ∑ b ∈ (actualPrimeSlotBox B out.middle).image List.prod,
      ∑ d ∈ (actualPrimeSlotBox B out.right).image List.prod,
        S * gamma out.left a * gamma out.middle b * gamma out.right d *
          ((ArithmeticFunction.moebius (small * (a * b * d)) : ℝ) * H (small * (a * b * d))) ∧
      (∀ n, |gamma out.left n| ≤ 1 ∧ (gamma out.left n ≠ 0 → Nat.Coprime n N)) ∧
      (∀ n, |gamma out.middle n| ≤ 1 ∧ (gamma out.middle n ≠ 0 → Nat.Coprime n N)) ∧
      (∀ n, |gamma out.right n| ≤ 1 ∧ (gamma out.right n ≠ 0 → Nat.Coprime (small*n) N)) := by
  intro input B out gamma S
  have hperm := actual_row4_slots_perm e h sigma m N cap k hk w z weight state hstate
    hN he0 he hsigma0 hsigma hwidth hmesh hj howned hfull ht hwinner
    p labels primeTail labelTail hshape hatom A hA hAupper
  have hperm' : (out.left ++ (out.middle ++ out.right)).Perm input := by
    simpa only [flatten, List.append_assoc] using hperm
  have hsmallcop : Nat.Coprime small N := by
    first | exact actualSmallRosserSupport_coprime_target N cap w hsmall
          | exact (actualSmallRosserSupport_coprime_target N cap w hsmall).symm
  have hgate (word : List ℕ) (n : ℕ) :
      |gamma word n| ≤ 1 ∧ (gamma word n ≠ 0 → Nat.Coprime n N) := by
    by_cases hn : Nat.Coprime n N
    · exact ⟨by simpa only [gamma, if_pos hn] using
        actualPrimeFineWord_normalized_abs_le_one N sigma word n, fun _ => hn⟩
    · simp [gamma, hn]
  refine ⟨?_, hgate out.left, hgate out.middle, ?_⟩
  · let F := fun n : ℕ => (ArithmeticFunction.moebius (small*n) : ℝ) *
      (if Nat.Coprime (small*n) N then H (small*n) else 0)
    let c' := c / (actualPrimeFineWordMultiplicity input : ℝ)
    calc
      _ = c' * ∑ ps ∈ actualPrimeSlotBox B input, F ps.prod :=
        (actualPrimeFineWord_original_scalar (by omega : 1 ≤ N) hsigma0 input horder small c
          (fun n => if Nat.Coprime (small*n) N then H (small*n) else 0)).symm
      _ = ∑ ps ∈ actualPrimeSlotBox B input, c' * F ps.prod := Finset.mul_sum _ _ _
      _ = ∑ ps ∈ actualPrimeSlotBox B (out.left ++ (out.middle ++ out.right)), c' * F ps.prod :=
        (actualPrimeSlotBox_product_sum_perm B hperm' (fun n => c' * F n)).symm
      _ = ∑ ls ∈ actualPrimeSlotBox B out.left,
          ∑ ms ∈ actualPrimeSlotBox B out.middle,
          ∑ rs ∈ actualPrimeSlotBox B out.right, c' * F (ls.prod * ms.prod * rs.prod) := by
        rw [actualPrimeSlotBox_product_sum_append B out.left (out.middle ++ out.right) (fun n => c' * F n)]
        apply Finset.sum_congr rfl
        intro ls _
        rw [actualPrimeSlotBox_product_sum_append B out.middle out.right (fun n => c' * F (ls.prod * n))]
        simp only [mul_assoc]
      _ = ∑ a ∈ (actualPrimeSlotBox B out.left).image List.prod,
          ∑ b ∈ (actualPrimeSlotBox B out.middle).image List.prod,
          ∑ d ∈ (actualPrimeSlotBox B out.right).image List.prod,
            S * actualNormalizedPrimeTupleCoefficient (actualPrimeSlotBox B out.left) out.left.length a *
              actualNormalizedPrimeTupleCoefficient (actualPrimeSlotBox B out.middle) out.middle.length b *
              actualNormalizedPrimeTupleCoefficient (actualPrimeSlotBox B out.right) out.right.length d *
              F (a*b*d) :=
        actualPrimeTuple_threeGroup_sum_normalized
          (actualPrimeSlotBox B out.left) (actualPrimeSlotBox B out.middle) (actualPrimeSlotBox B out.right)
          out.left.length out.middle.length out.right.length c' F
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro d _
        have hc : Nat.Coprime (small * (a*b*d)) N ↔
            Nat.Coprime a N ∧ Nat.Coprime b N ∧ Nat.Coprime d N := by
          simp only [Nat.coprime_mul_iff_left, and_assoc]
          exact ⟨fun h => h.2, fun h => ⟨hsmallcop, h⟩⟩
        dsimp only [gamma, F]
        by_cases ha : Nat.Coprime a N
        · by_cases hb : Nat.Coprime b N
          · by_cases hd : Nat.Coprime d N
            · rw [if_pos (hc.mpr ⟨ha,hb,hd⟩), if_pos ha, if_pos hb, if_pos hd]
            · rw [if_neg (fun hh => hd (hc.mp hh).2.2), if_neg hd]
              simp only [mul_zero, zero_mul]
          · rw [if_neg (fun hh => hb (hc.mp hh).2.1), if_neg hb]
            simp only [mul_zero, zero_mul]
        · rw [if_neg (fun hh => ha (hc.mp hh).1), if_neg ha]
          simp only [mul_zero, zero_mul]
  · intro n
    exact ⟨(hgate out.right n).1, fun hn =>
      Nat.coprime_mul_iff_left.mpr ⟨hsmallcop,(hgate out.right n).2 hn⟩⟩

end
end ImbalancedChen.Part3.ActualWSmallThirdAttachment
