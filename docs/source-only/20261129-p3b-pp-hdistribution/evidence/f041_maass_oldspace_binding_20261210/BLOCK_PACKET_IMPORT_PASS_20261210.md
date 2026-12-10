# F041 single-oldspace packet — import-only PASS
Baseline 40a452aecbeefff3d08b0ee9df0b7cb7b3175c90; source candidate f01aef57e5343b73b98a94efb01649d61ca06b56 unchanged. S1 b=3/4, original F041/F043 and S2 unchanged.

Import-only task 30ea38db46da46f3bf2695993b7e75b1, WORK=/workspace/b-f041-maass-import-only-20261210.4QdBI2. Actual exit 0, 14.74s wall, user 10.70s, system 3.64s, RSS 7285716 KiB, major faults 1689, fs inputs 60584, swaps 0. Same four imports, same LEAN_PATH as earlier strict attempt. PHASE_IMPORT_ONLY_PASS. Accepted same-family source SHA256 0c36ceb48edf4a4e9bb4f223643ab21100e74dec627ffb05e195688608e5e60b matched prior receipt. This proves imports worked in this run, not that the earlier 144.69s timeout was caused by elaboration; cold IO may differ. No dependency rebuild needed on this evidence.

Next distinct diagnostic 73912408f57e47f9bd7d6d5d540023d7, exact candidate source copied into Diagnostic.lean with six #check commands before theorem and local maxHeartbeats reduced from 800000 to 120000 to expose the first causal issue. Same inherited environment, no .olean output requested, lean -DElab.async=false -DwarningAsError=true Diagnostic.lean, timeout 65s, 4 CPUs / 10000 MiB. State at receipt: {"task_id":"73912408f57e47f9bd7d6d5d540023d7","state":"failed","cwd":"/workspace","timeout_seconds":80,"cpus":4,"memory_mib":10000,"created":1796871110.6575296,"started":1796871156.540071,"ended":1796871166.9893079,"exit_code":1,"cancel":0,"truncated":0}.
Output at receipt:
```
WORK=/workspace/b-f041-maass-block-diagnostic-20261210.dg7vqN
PHASE_DIAGNOSTIC
ImbalancedChen.Part3.OriginalContinuousPoincarePackets20261110.packet_L2 (N : ℕ) [NeZero N] (one : Bool) (S : Finset ℕ)
  (w : ℕ → ℂ) (ind : ℕ → ℤ) (hn : ∀ b ∈ S, ind b ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
  (hpos : tsupport ψ ⊆ Set.Ioi 0) : MemLp (packet N one S w ind ψ) 2 (carrierPushforward N)
ImbalancedChen.Part3.OriginalContinuousClassRemoval20261110.markedRow (S : Finset ℕ) (w : ℕ → ℂ) (index : ℕ → ℤ)
  (R : ℤ → ℂ) : ℂ
innerSL.{u_1, u_2} (𝕜 : Type u_1) {E : Type u_2} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
  E →L⋆[𝕜] E →L[𝕜] 𝕜
ImbalancedChen.Part3.M001.maass_packet_inner✝ (N : ℕ) [NeZero N] (one : Bool) (J : Finset ℕ) (w : ℕ → ℂ) (ind : ℕ → ℤ)
  (hn : ∀ n ∈ J, ind n ≠ 0) (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hp : tsupport ψ ⊆ Set.Ioi 0)
  (U : Gamma0OrbitSpace N → ℂ) (hU : MemLp U 2 (carrierPushforward N)) (ν : ℂ) (R : ℤ → ℂ)
  (hFourier :
    ∀ (m : ℤ), m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame one) U m y = orderRadial m ν y * R m) :
  inner ℂ (MemLp.toLp (packet N one J w ind ψ) ⋯) (MemLp.toLp U hU) = orderProbe 1 ψ ν * markedRow J w ind R
ImbalancedChen.Part3.ActualHolomorphicPacket20261209.finite_cauchy_parseval_packet✝.{u_1, u_2, u_3} {E : Type u_1}
  {ι : Type u_2} {τ : Type u_3} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι] [Fintype τ]
  (e : OrthonormalBasis ι ℂ E) (f : τ → E) (hf : ∀ (d : τ), ‖f d‖ = 1) (ξ : ι → τ → ℂ)
  (hExpand : ∀ (i : ι), e i = ∑ d, ξ i d • f d) (LA L1 : E →ₗ[ℂ] ℂ) (lam : τ → ℂ) (Λ : ℝ)
  (hlam : ∀ (d : τ), ‖lam d‖ ≤ Λ) (hRemove : ∀ (d : τ), LA (f d) = lam d * L1 (f d)) :
  ∑ i, ‖LA (e i)‖ ^ 2 ≤ (↑(Fintype.card τ) * ∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 * ∑ i, ‖L1 (e i)‖ ^ 2
ImbalancedChen.Part3.M001.F041Drappeau20261203.dephase✝ (s : ℤ) (A z n : ℕ) : ℂ
Diagnostic.lean:91:73: error: unsolved goals
case ha
N : ℕ
inst✝² : NeZero N
ι : Type u_1
τ : Type u_2
inst✝¹ : Fintype ι
inst✝ : Fintype τ
S : Submodule ℂ ↥(QuotientL2 N)
e : OrthonormalBasis ι ℂ ↥S
f : τ → ↥S
hf : ∀ (d : τ), ‖f d‖ = 1
ξ : ι → τ → ℂ
hExpand : ∀ (i : ι), e i = ∑ d, ξ i d • f d
U : ι → Gamma0OrbitSpace N → ℂ
F : τ → Gamma0OrbitSpace N → ℂ
hU : ∀ (i : ι), MemLp (U i) 2 (carrierPushforward N)
hF : ∀ (d : τ), MemLp (F d) 2 (carrierPushforward N)
hE : ∀ (i : ι), ↑(e i) = MemLp.toLp (U i) ⋯
hD : ∀ (d : τ), ↑(f d) = MemLp.toLp (F d) ⋯
ν : ℂ
R : ι → ℤ → ℂ
RD : τ → ℤ → ℂ
hRU :
  ∀ (i : ι) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (U i) m y = orderRadial m ν y * R i m
hRF :
  ∀ (d : τ) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (F d) m y = orderRadial m ν y * RD d m
ψ : ℝ → ℂ
hψ : Continuous ψ
hc : HasCompactSupport ψ
hp : tsupport ψ ⊆ Set.Ioi 0
hProbe : orderProbe 1 ψ ν ≠ 0
s : ℤ
A : ℕ
hs : s ≠ 0
hA : 0 < A
J : Finset ℕ
b : ℕ → ℂ
hJ : ∀ n ∈ J, 0 < n
lam : τ → ℂ
Λ : ℝ
hlam : ∀ (d : τ), ‖lam d‖ ≤ Λ
hDilation : ∀ (d : τ), ∀ n ∈ J, dephase s A N n * RD d (s * ↑A * ↑n) = lam d * (dephase s 1 N n * RD d (s * ↑n))
ind : ℕ → ℕ → ℤ := fun a n => s * ↑a * ↑n
w : ℕ → ℕ → ℂ := fun a n => b n * dephase s a N n
hn : ∀ (a : ℕ), 0 < a → ∀ n ∈ J, ind a n ≠ 0
B : (a : ℕ) → 0 < a → ↥(QuotientL2 N) := fun a ha => MemLp.toLp (packet N true J (w a) (ind a) ψ) ⋯
L : (a : ℕ) → 0 < a → ↥S →ₗ[ℂ] ℂ := fun a ha => ↑((innerSL ℂ) (B a ha)) ∘ₗ S.subtype
c : ℂ := orderProbe 1 ψ ν
P : ℕ → (ℤ → ℂ) → ℂ := fun a row => ∑ n ∈ J, w a n * row (ind a n)
hEvalE : ∀ (a : ℕ) (ha : 0 < a) (i : ι), (L a ha) (e i) = c * P a (R i)
hEvalD : ∀ (a : ℕ) (ha : 0 < a) (d : τ), (L a ha) (f d) = c * P a (RD d)
d : τ
⊢ 0 < 1

case ha
N : ℕ
inst✝² : NeZero N
ι : Type u_1
τ : Type u_2
inst✝¹ : Fintype ι
inst✝ : Fintype τ
S : Submodule ℂ ↥(QuotientL2 N)
e : OrthonormalBasis ι ℂ ↥S
f : τ → ↥S
hf : ∀ (d : τ), ‖f d‖ = 1
ξ : ι → τ → ℂ
hExpand : ∀ (i : ι), e i = ∑ d, ξ i d • f d
U : ι → Gamma0OrbitSpace N → ℂ
F : τ → Gamma0OrbitSpace N → ℂ
hU : ∀ (i : ι), MemLp (U i) 2 (carrierPushforward N)
hF : ∀ (d : τ), MemLp (F d) 2 (carrierPushforward N)
hE : ∀ (i : ι), ↑(e i) = MemLp.toLp (U i) ⋯
hD : ∀ (d : τ), ↑(f d) = MemLp.toLp (F d) ⋯
ν : ℂ
R : ι → ℤ → ℂ
RD : τ → ℤ → ℂ
hRU :
  ∀ (i : ι) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (U i) m y = orderRadial m ν y * R i m
hRF :
  ∀ (d : τ) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (F d) m y = orderRadial m ν y * RD d m
ψ : ℝ → ℂ
hψ : Continuous ψ
hc : HasCompactSupport ψ
hp : tsupport ψ ⊆ Set.Ioi 0
hProbe : orderProbe 1 ψ ν ≠ 0
s : ℤ
A : ℕ
hs : s ≠ 0
hA : 0 < A
J : Finset ℕ
b : ℕ → ℂ
hJ : ∀ n ∈ J, 0 < n
lam : τ → ℂ
Λ : ℝ
hlam : ∀ (d : τ), ‖lam d‖ ≤ Λ
hDilation : ∀ (d : τ), ∀ n ∈ J, dephase s A N n * RD d (s * ↑A * ↑n) = lam d * (dephase s 1 N n * RD d (s * ↑n))
ind : ℕ → ℕ → ℤ := fun a n => s * ↑a * ↑n
w : ℕ → ℕ → ℂ := fun a n => b n * dephase s a N n
hn : ∀ (a : ℕ), 0 < a → ∀ n ∈ J, ind a n ≠ 0
B : (a : ℕ) → 0 < a → ↥(QuotientL2 N) := fun a ha => MemLp.toLp (packet N true J (w a) (ind a) ψ) ⋯
L : (a : ℕ) → 0 < a → ↥S →ₗ[ℂ] ℂ := fun a ha => ↑((innerSL ℂ) (B a ha)) ∘ₗ S.subtype
c : ℂ := orderProbe 1 ψ ν
P : ℕ → (ℤ → ℂ) → ℂ := fun a row => ∑ n ∈ J, w a n * row (ind a n)
hEvalE : ∀ (a : ℕ) (ha : 0 < a) (i : ι), (L a ha) (e i) = c * P a (R i)
hEvalD : ∀ (a : ℕ) (ha : 0 < a) (d : τ), (L a ha) (f d) = c * P a (RD d)
d : τ
⊢ 0 < A
Diagnostic.lean:110:68: error: unsolved goals
case ha
N : ℕ
inst✝² : NeZero N
ι : Type u_1
τ : Type u_2
inst✝¹ : Fintype ι
inst✝ : Fintype τ
S : Submodule ℂ ↥(QuotientL2 N)
e : OrthonormalBasis ι ℂ ↥S
f : τ → ↥S
hf : ∀ (d : τ), ‖f d‖ = 1
ξ : ι → τ → ℂ
hExpand : ∀ (i : ι), e i = ∑ d, ξ i d • f d
U : ι → Gamma0OrbitSpace N → ℂ
F : τ → Gamma0OrbitSpace N → ℂ
hU : ∀ (i : ι), MemLp (U i) 2 (carrierPushforward N)
hF : ∀ (d : τ), MemLp (F d) 2 (carrierPushforward N)
hE : ∀ (i : ι), ↑(e i) = MemLp.toLp (U i) ⋯
hD : ∀ (d : τ), ↑(f d) = MemLp.toLp (F d) ⋯
ν : ℂ
R : ι → ℤ → ℂ
RD : τ → ℤ → ℂ
hRU :
  ∀ (i : ι) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (U i) m y = orderRadial m ν y * R i m
hRF :
  ∀ (d : τ) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (F d) m y = orderRadial m ν y * RD d m
ψ : ℝ → ℂ
hψ : Continuous ψ
hc : HasCompactSupport ψ
hp : tsupport ψ ⊆ Set.Ioi 0
hProbe : orderProbe 1 ψ ν ≠ 0
s : ℤ
A : ℕ
hs : s ≠ 0
hA : 0 < A
J : Finset ℕ
b : ℕ → ℂ
hJ : ∀ n ∈ J, 0 < n
lam : τ → ℂ
Λ : ℝ
hlam : ∀ (d : τ), ‖lam d‖ ≤ Λ
hDilation : ∀ (d : τ), ∀ n ∈ J, dephase s A N n * RD d (s * ↑A * ↑n) = lam d * (dephase s 1 N n * RD d (s * ↑n))
ind : ℕ → ℕ → ℤ := fun a n => s * ↑a * ↑n
w : ℕ → ℕ → ℂ := fun a n => b n * dephase s a N n
hn : ∀ (a : ℕ), 0 < a → ∀ n ∈ J, ind a n ≠ 0
B : (a : ℕ) → 0 < a → ↥(QuotientL2 N) := fun a ha => MemLp.toLp (packet N true J (w a) (ind a) ψ) ⋯
L : (a : ℕ) → 0 < a → ↥S →ₗ[ℂ] ℂ := fun a ha => ↑((innerSL ℂ) (B a ha)) ∘ₗ S.subtype
c : ℂ := orderProbe 1 ψ ν
P : ℕ → (ℤ → ℂ) → ℂ := fun a row => ∑ n ∈ J, w a n * row (ind a n)
hEvalE : ∀ (a : ℕ) (ha : 0 < a) (i : ι), (L a ha) (e i) = c * P a (R i)
hEvalD : ∀ (a : ℕ) (ha : 0 < a) (d : τ), (L a ha) (f d) = c * P a (RD d)
hRemove : ∀ (d : τ), (L A hA) (f d) = lam d * (L 1 ⋯) (f d)
hBound : ∑ i, ‖(L A hA) (e i)‖ ^ 2 ≤ (↑(Fintype.card τ) * ∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 * ∑ i, ‖(L 1 ⋯) (e i)‖ ^ 2
a : ℕ
ha : 0 < a
i : ι
a✝ : i ∈ Finset.univ
⊢ 0 < a
Diagnostic.lean:120:11: error(lean.unknownIdentifier): Unknown identifier `mul_le_mul_left₀`
Diagnostic.lean:121:4: error: No goals to be solved
Diagnostic.lean:64:73: error: unsolved goals
case ha
N : ℕ
inst✝² : NeZero N
ι : Type u_1
τ : Type u_2
inst✝¹ : Fintype ι
inst✝ : Fintype τ
S : Submodule ℂ ↥(QuotientL2 N)
e : OrthonormalBasis ι ℂ ↥S
f : τ → ↥S
hf : ∀ (d : τ), ‖f d‖ = 1
ξ : ι → τ → ℂ
hExpand : ∀ (i : ι), e i = ∑ d, ξ i d • f d
U : ι → Gamma0OrbitSpace N → ℂ
F : τ → Gamma0OrbitSpace N → ℂ
hU : ∀ (i : ι), MemLp (U i) 2 (carrierPushforward N)
hF : ∀ (d : τ), MemLp (F d) 2 (carrierPushforward N)
hE : ∀ (i : ι), ↑(e i) = MemLp.toLp (U i) ⋯
hD : ∀ (d : τ), ↑(f d) = MemLp.toLp (F d) ⋯
ν : ℂ
R : ι → ℤ → ℂ
RD : τ → ℤ → ℂ
hRU :
  ∀ (i : ι) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (U i) m y = orderRadial m ν y * R i m
hRF :
  ∀ (d : τ) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (F d) m y = orderRadial m ν y * RD d m
ψ : ℝ → ℂ
hψ : Continuous ψ
hc : HasCompactSupport ψ
hp : tsupport ψ ⊆ Set.Ioi 0
hProbe : orderProbe 1 ψ ν ≠ 0
s : ℤ
A : ℕ
hs : s ≠ 0
hA : 0 < A
J : Finset ℕ
b : ℕ → ℂ
hJ : ∀ n ∈ J, 0 < n
lam : τ → ℂ
Λ : ℝ
hlam : ∀ (d : τ), ‖lam d‖ ≤ Λ
hDilation : ∀ (d : τ), ∀ n ∈ J, dephase s A N n * RD d (s * ↑A * ↑n) = lam d * (dephase s 1 N n * RD d (s * ↑n))
ind : ℕ → ℕ → ℤ := fun a n => s * ↑a * ↑n
w : ℕ → ℕ → ℂ := fun a n => b n * dephase s a N n
hn : ∀ (a : ℕ), 0 < a → ∀ n ∈ J, ind a n ≠ 0
B : (a : ℕ) → 0 < a → ↥(QuotientL2 N) := fun a ha => MemLp.toLp (packet N true J (w a) (ind a) ψ) ⋯
L : (a : ℕ) → 0 < a → ↥S →ₗ[ℂ] ℂ := fun a ha => ↑((innerSL ℂ) (B a ha)) ∘ₗ S.subtype
c : ℂ := orderProbe 1 ψ ν
P : ℕ → (ℤ → ℂ) → ℂ := fun a row => ∑ n ∈ J, w a n * row (ind a n)
hEvalE : ∀ (a : ℕ) (ha : 0 < a) (i : ι), (L a ha) (e i) = c * P a (R i)
hEvalD : ∀ (a : ℕ) (ha : 0 < a) (d : τ), (L a ha) (f d) = c * P a (RD d)
hRemove : ∀ (d : τ), (L A hA) (f d) = lam d * (L 1 ⋯) (f d)
hBound : ‖c‖ ^ 2 * ∑ i, ‖P A (R i)‖ ^ 2 ≤ (↑(Fintype.card τ) * ∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 * ∑ i, ‖(L 1 ⋯) (e i)‖ ^ 2
hEnergy : ∀ (a : ℕ) (ha : 0 < a), ∑ i, ‖(L a ha) (e i)‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ‖P a (R i)‖ ^ 2
⊢ 0 < 1

case ha
N : ℕ
inst✝² : NeZero N
ι : Type u_1
τ : Type u_2
inst✝¹ : Fintype ι
inst✝ : Fintype τ
S : Submodule ℂ ↥(QuotientL2 N)
e : OrthonormalBasis ι ℂ ↥S
f : τ → ↥S
hf : ∀ (d : τ), ‖f d‖ = 1
ξ : ι → τ → ℂ
hExpand : ∀ (i : ι), e i = ∑ d, ξ i d • f d
U : ι → Gamma0OrbitSpace N → ℂ
F : τ → Gamma0OrbitSpace N → ℂ
hU : ∀ (i : ι), MemLp (U i) 2 (carrierPushforward N)
hF : ∀ (d : τ), MemLp (F d) 2 (carrierPushforward N)
hE : ∀ (i : ι), ↑(e i) = MemLp.toLp (U i) ⋯
hD : ∀ (d : τ), ↑(f d) = MemLp.toLp (F d) ⋯
ν : ℂ
R : ι → ℤ → ℂ
RD : τ → ℤ → ℂ
hRU :
  ∀ (i : ι) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (U i) m y = orderRadial m ν y * R i m
hRF :
  ∀ (d : τ) (m : ℤ),
    m ≠ 0 → ∀ (y : ℝ), 0 < y → frameFourier N ⋯ (originalFrame true) (F d) m y = orderRadial m ν y * RD d m
ψ : ℝ → ℂ
hψ : Continuous ψ
hc : HasCompactSupport ψ
hp : tsupport ψ ⊆ Set.Ioi 0
hProbe : orderProbe 1 ψ ν ≠ 0
s : ℤ
A : ℕ
hs : s ≠ 0
hA : 0 < A
J : Finset ℕ
b : ℕ → ℂ
hJ : ∀ n ∈ J, 0 < n
lam : τ → ℂ
Λ : ℝ
hlam : ∀ (d : τ), ‖lam d‖ ≤ Λ
hDilation : ∀ (d : τ), ∀ n ∈ J, dephase s A N n * RD d (s * ↑A * ↑n) = lam d * (dephase s 1 N n * RD d (s * ↑n))
ind : ℕ → ℕ → ℤ := fun a n => s * ↑a * ↑n
w : ℕ → ℕ → ℂ := fun a n => b n * dephase s a N n
hn : ∀ (a : ℕ), 0 < a → ∀ n ∈ J, ind a n ≠ 0
B : (a : ℕ) → 0 < a → ↥(QuotientL2 N) := fun a ha => MemLp.toLp (packet N true J (w a) (ind a) ψ) ⋯
L : (a : ℕ) → 0 < a → ↥S →ₗ[ℂ] ℂ := fun a ha => ↑((innerSL ℂ) (B a ha)) ∘ₗ S.subtype
c : ℂ := orderProbe 1 ψ ν
P : ℕ → (ℤ → ℂ) → ℂ := fun a row => ∑ n ∈ J, w a n * row (ind a n)
hEvalE : ∀ (a : ℕ) (ha : 0 < a) (i : ι), (L a ha) (e i) = c * P a (R i)
hEvalD : ∀ (a : ℕ) (ha : 0 < a) (d : τ), (L a ha) (f d) = c * P a (RD d)
hRemove : ∀ (d : τ), (L A hA) (f d) = lam d * (L 1 ⋯) (f d)
hBound : ∑ i, ‖(L A hA) (e i)‖ ^ 2 ≤ (↑(Fintype.card τ) * ∑ i, ∑ d, ‖ξ i d‖ ^ 2) * Λ ^ 2 * ∑ i, ‖(L 1 ⋯) (e i)‖ ^ 2
hEnergy : ∀ (a : ℕ) (ha : 0 < a), ∑ i, ‖(L a ha) (e i)‖ ^ 2 = ‖c‖ ^ 2 * ∑ i, ‖P a (R i)‖ ^ 2
⊢ 0 < A
Diagnostic.lean:100:17: error: This simp argument is unused:
  Int.ofNat_one

Hint: Omit it from the simp argument list.
  [apply] simp only [mul_one] at hh ⊢

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
'ImbalancedChen.Part3.M001.actual_maass_oldspace_block_packet' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
Command exited with non-zero status 1
	Command being timed: "timeout 65s lean -DElab.async=false -DwarningAsError=true Diagnostic.lean"
	User time (seconds): 8.29
	System time (seconds): 2.10
	Percent of CPU this job got: 100%
	Elapsed (wall clock) time (h:mm:ss or m:ss): 0:10.35
	Average shared text size (kbytes): 0
	Average unshared data size (kbytes): 0
	Average stack size (kbytes): 0
	Average total size (kbytes): 0
	Maximum resident set size (kbytes): 7312748
	Average resident set size (kbytes): 0
	Major (requiring I/O) page faults: 5
	Minor (reclaiming a frame) page faults: 163276
	Voluntary context switches: 498
	Involuntary context switches: 53
	Swaps: 0
	File system inputs: 128
	File system outputs: 0
	Socket messages sent: 0
	Socket messages received: 0
	Signals delivered: 0
	Page size (bytes): 4096
	Exit status: 1

```
This is diagnostic only; even if successful, strict build of exact source, axiom check and independent kernel replay remain required. No production source edits, no invented proof error, no further compile tasks queued by this round.

Source audit: Part3ActualMaassBasisFourierRows.actual_maass_basis_fourier_rows supplies the original rows; Part3RealBesselTailKSelection.actualRealK_ne_zero supplies positive-argument nonvanishing for exceptional real order; Part3ImaginaryRadialCanonicalKSelection imports Part3ActualImaginaryKNonzero. These existing suppliers should be reused when discharging the common probe existence on actual eigenvalues; do not introduce new external premises. No new proof of probe or aggregate applicability claimed.

Terminal delta: S1 hUpper/F041 S03/S04 | actual_maass_oldspace_block_packet | maassPacket_of_classical and exceptionalPacket_of_local_ABL | before: cause of strict timeout unresolved | after: successful import-only check, bounded elaboration diagnostic as above; candidate remains SOURCE_ONLY until exact strict and kernel PASS, actual oldspace applicability and aggregation missing | new accepted declarations 0, finite certificate coverage 0, original/S1 closures 0 | F041/F043 OPEN. No new external inputs, no A/C/G19/cache changes. Next obtain diagnostic result, fix first actual source error if present, otherwise use evidence to distinguish resource bottleneck; avoid blind retries. Fast feedback skill reread, supporting references previously unavailable.