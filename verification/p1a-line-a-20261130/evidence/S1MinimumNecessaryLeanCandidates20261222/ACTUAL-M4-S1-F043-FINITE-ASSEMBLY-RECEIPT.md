# Native M4 F043 actual signed finite assembly

2026-12-22 Beijing. Native Arm64 Lean 4.33.0-rc1, pinned Mathlib. Target-only task dd63460b1c5b477c8fe6870198066f69 output status succeeded, no truncation, full verification marker; separate get_task timed out, not treated as proof failure or a duplicate dispatch. Original two attempts cf15aba79d894e7fa654daac561c72d1 and 2d8af7c875e24df683357722f6af4145 had only reported elaboration/linter failures. Exact final source b11a10d8cb830557281d55ebb62f86b8251ffd6b, blob 2bc1cfff6d896e85502c53a2d5b78abe982ae348, SHA256 7d532bcab1e810849e264f661b93d925b10d170ea55b95790eb0296ef3d11fb6. No changed theorem statements or mathematics.

Scope: four actual finite signed kernel/type, five-axis multiplicity, exact receiver primitive PP, and modes/remainder assembly statements checked. hCoeff is still a row-wise pointwise coefficient identity, not an already summed assumed analytic estimate. Real F043 atlas/HB/Fourier/sharp-collar decomposition and actual F041 admissibility remain independently audited source mathematics. This is not whole F043 or S1 acceptance. No cold historical graph or numeric replay required.

```text
7d532bcab1e810849e264f661b93d925b10d170ea55b95790eb0296ef3d11fb6  ImbalancedChen/S1F043FiniteSignedPhysicalAssembly.lean
        1.53 real         1.00 user         0.68 sys
          2786852864  maximum resident set size
                   0  average shared memory size
                   0  average unshared data size
                   0  average unshared stack size
              218489  page reclaims
                   0  page faults
                   0  swaps
                   0  block input operations
                   0  block output operations
                   0  messages sent
                   0  messages received
                   0  signals received
                   0  voluntary context switches
                6187  involuntary context switches
         22951635737  instructions retired
          7120522428  cycles elapsed
           459139392  peak memory footprint
replaying ImbalancedChen.S1F043FiniteSignedPhysicalAssembly
ImbalancedChen.S1F043.kernel_mul_eq_medium (N n m q : ℕ) :
  ImbalancedChen.S1F043.kernel N (n * m, q) =
    (if ↑(n * m) % ↑q = ↑N % ↑q then 1 else 0) - (if (n * m).Coprime q then 1 else 0) / ↑q.totient
'ImbalancedChen.S1F043.kernel_mul_eq_medium' depends on axioms: [propext, Classical.choice, Quot.sound]
ImbalancedChen.S1F043.signed_tensor_sum_eq_fibre (N : ℕ) (A B D E G : Finset ℕ) (α β γ₁ γ₂ γ₃ : ℕ → ℂ)
  (R : Finset ImbalancedChen.S1F043.PhysicalRow)
  (hR : ∀ x ∈ (D.product (E.product G)).product (A.product B), ImbalancedChen.S1F043.tensorKey x ∈ R) :
  ∑ q₁ ∈ D,
      ∑ q₂ ∈ E,
        ∑ q₃ ∈ G,
          γ₁ q₁ * γ₂ q₂ * γ₃ q₃ * ∑ n ∈ A, ∑ m ∈ B, α n * β m * ImbalancedChen.S1F043.kernel N (n * m, q₁ * q₂ * q₃) =
    ∑ p ∈ R,
      ImbalancedChen.S1F043.fibre ((D.product (E.product G)).product (A.product B)) ImbalancedChen.S1F043.tensorKey
          (ImbalancedChen.S1F043.tensorRowWeight α β γ₁ γ₂ γ₃) p *
        ImbalancedChen.S1F043.kernel N p
'ImbalancedChen.S1F043.signed_tensor_sum_eq_fibre' depends on axioms: [propext, Classical.choice, Quot.sound]
ImbalancedChen.S1F043.physicalPP_eq_rows (W : ImbalancedChen.S1WarmStarts.PhysicalWeight) (N : ℕ)
  (R : Finset ImbalancedChen.S1F043.PhysicalRow) (hR : (ImbalancedChen.chenPrimePrefix N).product W.active ⊆ R) :
  ↑(W.pp N) = ∑ p ∈ R, ImbalancedChen.S1F043.originalRowWeight W N p * ImbalancedChen.S1F043.kernel N p
'ImbalancedChen.S1F043.physicalPP_eq_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
ImbalancedChen.S1F043.physicalPP_eq_modes_add_remainder.{u_1} {ι : Type u_1}
  (W : ImbalancedChen.S1WarmStarts.PhysicalWeight) (N : ℕ) (R : Finset ImbalancedChen.S1F043.PhysicalRow) (J : Finset ι)
  (mode : ι → ImbalancedChen.S1F043.PhysicalRow → ℂ) (rem : ImbalancedChen.S1F043.PhysicalRow → ℂ)
  (hR : (ImbalancedChen.chenPrimePrefix N).product W.active ⊆ R)
  (hCoeff : ∀ p ∈ R, ImbalancedChen.S1F043.originalRowWeight W N p = ∑ j ∈ J, mode j p + rem p) :
  ↑(W.pp N) =
    ∑ j ∈ J, ∑ p ∈ R, mode j p * ImbalancedChen.S1F043.kernel N p + ∑ p ∈ R, rem p * ImbalancedChen.S1F043.kernel N p
'ImbalancedChen.S1F043.physicalPP_eq_modes_add_remainder' depends on axioms: [propext, Classical.choice, Quot.sound]
S1F043FiniteSignedPhysicalAssembly-fix2.strict.log 777 24937ffb9f821cb37a870a897e81dfe8a7a0777de52960e18d29f6c437096b28
S1F043FiniteSignedPhysicalAssembly-fix2.stock.log 60 cd523bfbdf66ded98519a47bb25ef6754dea7d9a275cb811636b45aaf45bbdc7
S1F043FiniteSignedPhysicalAssembly-fix2.axioms.log 2355 001f5767e92fe3fe6b4cc23aed8575e734be7f2f601988b930cb7a45e79e6514
S1F043FiniteSignedPhysicalAssembly.olean 226624 4afb9a8a60b409d27f9115c7d17918e3633b23bd5636d1d4becaf8a349c633a4
VERIFIED_F043_FINITE_SIGNED_PHYSICAL_ASSEMBLY

```
