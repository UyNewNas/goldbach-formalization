import ImbalancedChen.P5OriginalRestoreBoxedIntegral
import ImbalancedChen.ActualPrimeIcoCellTestFunctions

/-! F073: one actual restored policy over the original m800 clipped
grid. Distinct grid boxes cannot overlap. Internal layer boundaries are
not separate policy decisions: their eight integrals bound the integral
of the same clipped box. The finite rational certificate row checks
are explicit; this file does not assert their numerical replay in Lean. -/
namespace ImbalancedChen.P5OriginalRestoreThirdEnvelope

noncomputable section
open scoped Classical BigOperators
open Filter Topology MeasureTheory
open P2LowerCapPlanIntegerRetention
open P2OriginalLowerCompactStartCapConstructor
open P2OriginalLowerWholeBoxBranchSelect (CandidateBank)
open P5OriginalStartsCommonBetaCount

def m800Lo (box : Fin 4 → ℕ) (i : Fin 4) : ℝ := (box i:ℝ)/800
def m800Hi (box : Fin 4 → ℕ) (i : Fin 4) : ℝ := ((box i:ℝ)+1)/800

def m800Lo5 (box : Fin 4 → ℕ) : Fin 5 → ℝ :=
  ![m800Lo box 0,m800Lo box 1,m800Lo box 2,0,0]
def m800Hi5 (box : Fin 4 → ℕ) : Fin 5 → ℝ :=
  ![m800Hi box 0,m800Hi box 1,m800Hi box 2,0,0]

def m800U3 (box : Fin 4 → ℕ) : ℝ := thirdBoxUpper (m800Lo5 box) (m800Hi5 box)

def m800ClipForms : Fin 2 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ![-primeOwnCubeLinearForm 3,primeOwnCubeLinearForm 3]

def m800Forms := primeIcoBoxGateForms m800ClipForms

def m800Bounds (box : Fin 4 → ℕ) (a0 a1 : ℝ) : Fin 10 → ℝ :=
  primeIcoBoxGateBounds (m800Lo box) (m800Hi box) ![-a0,a1]

def m800Region (box : Fin 4 → ℕ) (a0 a1 : ℝ) : Set (Fin 4 → ℝ) :=
  primeAffineGateRegion m800Forms (m800Bounds box a0 a1)

theorem m800Forms_ne_zero : ∀ j,m800Forms j ≠ 0 := by
  apply primeIcoBoxGateForms_ne_zero
  intro j
  fin_cases j
  · exact neg_ne_zero.mpr (primeOwnCubeLinearForm_ne_zero 3)
  · exact primeOwnCubeLinearForm_ne_zero 3

theorem mem_m800Region (box : Fin 4 → ℕ) (a0 a1 : ℝ) (t : Fin 4 → ℝ) :
    t  ∈  m800Region box a0 a1 ↔
      (∀ i, m800Lo box i < t i ∧ t i < m800Hi box i) ∧
      a0 < primeTupleOwnCubeForm (k:=3) t ∧ primeTupleOwnCubeForm (k:=3) t < a1 := by
  unfold m800Region m800Forms m800Bounds
  rw [mem_primeIcoBoxStrictGateRegion]
  simp [primeAffineGateRegion,m800ClipForms,Fin.forall_fin_succ]

/-- The original integer grid gives literal disjointness; no pairwise
disjointness hypothesis on a free set library remains. -/
theorem m800Region_disjoint {i j : Fin 4 → ℕ} (hij : i ≠ j)
    (a0 a1 b0 b1 : ℝ) : Disjoint (m800Region i a0 a1) (m800Region j b0 b1) := by
  apply Set.disjoint_left.mpr
  intro t ht hu
  have hi := ((mem_m800Region i a0 a1 t).mp ht).1
  have hj := ((mem_m800Region j b0 b1 t).mp hu).1
  apply hij
  funext k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have hc : m800Hi i k  ≤  m800Lo j k := by
      unfold m800Hi m800Lo
      have hn : i k+1 ≤ j k := by omega
      have hh : (i k:ℝ)+1 ≤ (j k:ℝ) := by exact_mod_cast hn
      linarith
    exact (not_lt_of_ge hc) ((hj k).1.trans (hi k).2)
  · have hc : m800Hi j k  ≤  m800Lo i k := by
      unfold m800Hi m800Lo
      have hn : j k+1 ≤ i k := by omega
      have hh : (j k:ℝ)+1 ≤ (i k:ℝ) := by exact_mod_cast hn
      linarith
    exact (not_lt_of_ge hc) ((hi k).1.trans (hj k).2)

/-- Each exact rational row check in the source, including its buffered
old history and selected square gates, supplies the geometry needed by
the already-proved boxed-slab limit. -/
theorem m800_region_legal (box : Fin 4 → ℕ) (I : Finset (Fin 4))
    (rho c a0 a1 : ℝ) (hrho : 0 ≤ rho) (hrhomax : rho ≤ 1/2500)
    (hord : StrictAnti box)
    (hl : (249/448-19/125:ℝ)/9  ≤  m800Lo box 3)
    (hh : m800Hi box 0  ≤  19/125)
    (hhist : m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho)
    (hc : c = min ((1+∑ i  ∈  I,m800Lo box i)/2)
      (min ((32-34*(∑ i  ∈  I,m800Hi box i))/39)
        (57/64-3*(∑ i  ∈  I,m800Hi box i)/2)) - (13977600:ℝ)⁻¹)
    (hFull : ∀ j : Fin 4,
      (∑ i  ∈  Finset.univ.filter (fun i => i<j),m800Hi box i)+2*m800Hi box j < c)
    (hSel : ∀ j : Fin 4, j ∉ I →
      (∑ i  ∈  I,m800Hi box i) +
      (∑ i  ∈  Finset.univ.filter (fun i => i<j ∧ i ∉ I),m800Hi box i)+2*m800Hi box j < c)
    (ha0 : m800U3 box+(13977600:ℝ)⁻¹ ≤ a0)
    (ha1 : a1 ≤ c-(13977600:ℝ)⁻¹)
    (t : Fin 4 → ℝ) (ht : t ∈ m800Region box a0 a1) :
    (t  ∈  logPrimeBox (fun _ => (1/25:ℝ)) (fun _ => (19/125:ℝ)) ∧
      StrictAnti t ∧ 2*t 0 < baselineCap rho ∧
      t 0+3*t 1 < baselineCap rho ∧ t 0+3*t 1 < c ∧
      primeTupleOwnCubeForm (k:=3) t < c) ∧
    (∀ i : Fin 3, m800Lo5 box (Fin.castAdd 2 i) ≤ t i.castSucc ∧
      t i.castSucc ≤ m800Hi5 box (Fin.castAdd 2 i)) ∧
    m800U3 box ≤ primeTupleOwnCubeForm (k:=3) t ∧
    2<(c-∑ i,t i)/t 3 ∧ (c-∑ i,t i)/t 3<3 := by
  obtain ⟨hbox,hslab⟩ := (mem_m800Region box a0 a1 t).mp ht
  have hU : (249/448:ℝ) ≤ m800U3 box := le_max_left _ _
  have hg := slanted_restore_gates (m800Lo box) (m800Hi box) t I
    13977600 (m800U3 box) (m800U3 box) c a0 a1 (by norm_num)
    (fun i => ⟨(hbox i).1.le,(hbox i).2.le⟩) hl hU le_rfl hc hFull hSel ha0 ha1 hslab
  have hanti : StrictAnti t := by
    intro i j hij
    have hn : box j+1 ≤ box i := by have := hord hij; omega
    have hc' : m800Hi box j ≤ m800Lo box i := by
      unfold m800Hi m800Lo
      have hh' : (box j:ℝ)+1 ≤ (box i:ℝ) := by exact_mod_cast hn
      linarith
    exact (hbox j).2.trans_le (hc'.trans (hbox i).1.le)
  have hlog : t  ∈  logPrimeBox (fun _ => (1/25:ℝ)) (fun _ => (19/125:ℝ)) := by
    apply mem_logPrimeBox.mpr
    intro i
    have hlo : m800Lo box 3 ≤ m800Lo box i := by
      unfold m800Lo
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast hord.antitone (show i ≤ (3:Fin 4) by omega)
    have hhi : m800Hi box i ≤ m800Hi box 0 := by
      unfold m800Hi
      have hn : (box i:ℝ) ≤ (box 0:ℝ) := by
        exact_mod_cast hord.antitone (show (0:Fin 4) ≤ i by omega)
      linarith
    exact ⟨by linarith [hl,hlo,(hbox i).1],(hbox i).2.trans_le (hhi.trans hh)⟩
  have h1 : 2*t 0<baselineCap rho := by
    unfold baselineCap
    linarith [(hbox 0).2]
  have h2 : t 0+3*t 1 < baselineCap rho := by
    linarith [(hbox 0).2,(hbox 1).2]
  have hseed : baselineCap rho ≤ m800U3 box := by
    unfold baselineCap
    linarith
  refine ⟨⟨hlog,hanti,h1,h2,h2.trans_le
    (hseed.trans (hg.1.trans hg.2.1.le)),hg.2.1⟩,?_,hg.1,hg.2.2.2.2.2.1,?_⟩
  · intro i
    fin_cases i
    · exact ⟨(hbox 0).1.le,(hbox 0).2.le⟩
    · exact ⟨(hbox 1).1.le,(hbox 1).2.le⟩
    · exact ⟨(hbox 2).1.le,(hbox 2).2.le⟩
  · exact hg.2.2.2.2.2.2.trans (by norm_num)

/-- F073 finite union on ONE actual compact tent policy. Each grid
index is selected only once and uses its own frozen cap. This theorem
requires the actual finite row inequalities, not a supplied integral
limit or free disjointness of the region library. -/
theorem tendsto_m800_restored_union {m : ℕ} (S : CompactStart)
    (bank : CandidateBank m) (buffer : ℚ) (rho : ℝ)
    (hb : 0<buffer) (hrho : 0 ≤ rho) (hrhomax : rho ≤ 1/2500)
    (hS : S.start=.second) (he : (S.epsilon:ℝ) ≤ 1/25)
    (J : Finset (Fin 4 → ℕ)) (I : (Fin 4 → ℕ) → Finset (Fin 4))
    (c a0 a1 : (Fin 4 → ℕ) → ℝ)
    (hrows : ∀ box  ∈  J,
      StrictAnti box ∧
      (249/448-19/125:ℝ)/9 ≤ m800Lo box 3 ∧ m800Hi box 0 ≤ 19/125 ∧
      m800Hi box 0+3*m800Hi box 1 ≤ baselineCap rho ∧
      c box = min ((1+∑ i  ∈  I box,m800Lo box i)/2)
        (min ((32-34*(∑ i  ∈  I box,m800Hi box i))/39)
          (57/64-3*(∑ i  ∈  I box,m800Hi box i)/2)) - (13977600:ℝ)⁻¹ ∧
      (∀ j : Fin 4,(∑ i  ∈  Finset.univ.filter (fun i => i<j),m800Hi box i)+
        2*m800Hi box j < c box) ∧
      (∀ j : Fin 4,j ∉ I box →
        (∑ i  ∈  I box,m800Hi box i) +
        (∑ i  ∈  Finset.univ.filter (fun i => i<j ∧ i ∉ I box),m800Hi box i)+
          2*m800Hi box j < c box) ∧
      m800U3 box+(13977600:ℝ)⁻¹ ≤ a0 box ∧ a1 box ≤ c box-(13977600:ℝ)⁻¹) :
    let P := boxedPlan S (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer rho
    let old := fun N => retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
    let pick := fun N box => slabPick N (m800Region box (a0 box) (a1 box))
    let Q := fun (N : ℕ) box (_ : List ℕ) => (N:ℝ)^c box
    Tendsto (fun N : ℕ =>
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (old N) (restoreFamilyPick J (pick N))
          (restoreFamilyLevel J (pick N) (Q N))) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N:ℝ) / singularSeries N)
      (atTop ⊓ Filter.principal {N : ℕ | 0<N ∧ Even N})
      (𝓝 (∑ box  ∈  J, ∫ t in m800Region box (a0 box) (a1 box),
        4*(Real.log ((c box-∑ i,t i)/t 3-1)/((c box-∑ i,t i)/t 3)) /
          (t 0*t 1*t 2*t 3^2))) := by
  dsimp only
  let P := boxedPlan S (P2OriginalLowerWholeBoxBranchSelect.select S bank buffer) buffer rho
  let old := fun N => retainEven P (S.epsilon:ℝ) (startCutoff S.start:ℝ) (baselineCap rho) N
  let pick := fun N box => slabPick N (m800Region box (a0 box) (a1 box))
  let Q := fun (N : ℕ) box (_ : List ℕ) => (N:ℝ)^c box
  have hlim := tendsto_finsetSum J (fun box hbox => by
    obtain ⟨ho,hl,hh,hhist,hc,hFull,hSel,ha0,ha1⟩ := hrows box hbox
    have hg := m800_region_legal box (I box) rho (c box) (a0 box) (a1 box)
      hrho hrhomax ho hl hh hhist hc hFull hSel ha0 ha1
    exact tendsto_boxed_restored_slab S bank buffer rho (1/25) (c box)
      hb hrho hS (by norm_num) (by norm_num) he (m800Lo5 box) (m800Hi5 box)
      m800Forms (m800Bounds box (a0 box) (a1 box)) m800Forms_ne_zero
      (fun t ht => (hg t ht).1) (fun t ht => (hg t ht).2.1)
      (fun t ht => (hg t ht).2.2.1) (fun t ht => (hg t ht).2.2.2))
  apply hlim.congr'
  apply Filter.Eventually.of_forall
  intro N
  have hdisj : ∀ pre : List ℕ, pre.length=4 →
      ∀ i  ∈  J, ∀ j  ∈  J, i ≠ j → pick N i pre=true → pick N j pre=false := by
    intro pre _ i _ j _ hij hi
    apply Bool.eq_false_iff.mpr
    intro hj
    have hdi := Set.disjoint_left.mp (m800Region_disjoint hij (a0 i) (a1 i) (a0 j) (a1 j))
    exact hdi (decide_eq_true_eq.mp hi) (decide_eq_true_eq.mp hj)
  change (∑ box  ∈  J, (rawFullStart N (cutoffH N)
      (restoredStartRetain (old N) (pick N box) (Q N box)) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N:ℝ) / singularSeries N) =
      (rawFullStart N (cutoffH N)
        (restoredStartRetain (old N) (restoreFamilyPick J (pick N))
          (restoreFamilyLevel J (pick N) (Q N))) -
        rawFullStart N (cutoffH N) (old N)) * Real.log (N:ℝ) / singularSeries N
  rw [rawFullStart_restoration_finset J N (cutoffH N) (old N) (pick N) (Q N) hdisj,
    Finset.sum_mul,Finset.sum_div]

end
end ImbalancedChen.P5OriginalRestoreThirdEnvelope

