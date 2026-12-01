import ImbalancedChen.P3BRowIntervalConductorPayment
import ImbalancedChen.P4BLabelledPairDictionary

/-! The exact upper rank-two curved region, without smoothing or a
Heath--Brown replacement. Each box row is one natural-number interval,
and the two actual prime indicators are the original coefficient rows. -/
namespace ImbalancedChen.P3BActualPairRowInterval
noncomputable section
open Classical Finset AnalyticNumberTheory.LargeSieve
open scoped BigOperators
open P3BRowPrefixPrimitiveLS

def geom (b : ℝ) (N : ℕ) (T : ℝ) (m n : ℕ) : Prop :=
  m ≤ n ∧ (n:ℝ)^b<(m:ℝ) ∧ T ≤ ((m*n:ℕ):ℝ) ∧ m*n ≤ N

def window (b : ℝ) (N : ℕ) (T : ℝ) (m Mb Nb : ℕ) : Finset ℕ :=
  (Ioc 0 Nb).filter (fun j=>geom b N T m (Mb+j))

def lo (b : ℝ) (N : ℕ) (T : ℝ) (m Mb Nb : ℕ) : ℕ :=
  if h : (window b N T m Mb Nb).Nonempty then (window b N T m Mb Nb).min' h-1 else 0

def hi (b : ℝ) (N : ℕ) (T : ℝ) (m Mb Nb : ℕ) : ℕ :=
  if h : (window b N T m Mb Nb).Nonempty then (window b N T m Mb Nb).max' h else 0

private theorem window_convex {b : ℝ} (hb : 0 ≤ b) (N : ℕ) (T : ℝ) (m Mb Nb : ℕ)
    {x y j : ℕ} (hx : x ∈ window b N T m Mb Nb) (hy : y ∈ window b N T m Mb Nb)
    (hxj : x ≤ j) (hjy : j ≤ y) : j ∈ window b N T m Mb Nb := by
  obtain ⟨hx',hgx⟩ := mem_filter.mp hx
  obtain ⟨hy',hgy⟩ := mem_filter.mp hy
  have hnat1 : Mb+x ≤ Mb+j := Nat.add_le_add_left hxj _
  have hnat2 : Mb+j ≤ Mb+y := Nat.add_le_add_left hjy _
  have hp : ((Mb+j:ℕ):ℝ)^b ≤ ((Mb+y:ℕ):ℝ)^b :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hnat2) hb
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hx').1.trans_le hxj,
    hjy.trans (mem_Ioc.mp hy').2⟩,?_⟩
  exact ⟨hgx.1.trans hnat1,hp.trans_lt hgy.2.1,
    hgx.2.2.1.trans (by exact_mod_cast Nat.mul_le_mul_left m hnat1),
    (Nat.mul_le_mul_left m hnat2).trans hgy.2.2.2⟩

/-- The actual curved geometry at a fixed first integer is an exact
interval of the second integer offsets, including its strict power wall. -/
theorem window_eq_Ioc (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (T : ℝ) (m Mb Nb : ℕ) :
    window b N T m Mb Nb=Ioc (lo b N T m Mb Nb) (hi b N T m Mb Nb) := by
  unfold lo hi
  split_ifs with h
  · have hmin := (window b N T m Mb Nb).min'_mem h
    have hmax := (window b N T m Mb Nb).max'_mem h
    have hmin0 : 0<(window b N T m Mb Nb).min' h := (mem_Ioc.mp (mem_filter.mp hmin).1).1
    ext j
    rw [mem_Ioc]
    constructor
    · intro hj
      have h1 := (window b N T m Mb Nb).min'_le j hj
      have h2 := (window b N T m Mb Nb).le_max' j hj
      omega
    · rintro ⟨h1,h2⟩
      have hjmin : (window b N T m Mb Nb).min' h ≤ j := by omega
      exact window_convex hb N T m Mb Nb hmin hmax hjmin h2
  · have h0 : window b N T m Mb Nb=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [h0]
    simp

theorem lo_le_hi (b : ℝ) (N : ℕ) (T : ℝ) (m Mb Nb : ℕ) :
    lo b N T m Mb Nb ≤ hi b N T m Mb Nb := by
  unfold lo hi
  split_ifs with h
  · have hm := (window b N T m Mb Nb).le_max' _ ((window b N T m Mb Nb).min'_mem h)
    omega
  · rfl

theorem hi_le_length (b : ℝ) (N : ℕ) (T : ℝ) (m Mb Nb : ℕ) :
    hi b N T m Mb Nb ≤ Nb := by
  unfold hi
  split_ifs with h
  · exact (mem_Ioc.mp (mem_filter.mp ((window b N T m Mb Nb).max'_mem h)).1).2
  · exact Nat.zero_le _

def primeRow (m : ℤ) : ℂ := if m.toNat.Prime then 1 else 0

theorem primeRow_norm_le (m : ℤ) : ‖primeRow m‖ ≤ 1 := by
  unfold primeRow
  split_ifs <;> simp

/-- The literal subset of the actual ordered prime-pair source in a
half-open integer box. -/
def pairBox (b : ℝ) (N : ℕ) (T : ℝ) (Ma Mb Na Nb : ℕ) : Finset (ℕ×ℕ) :=
  (realHalfProductPairs b N T).filter
    (fun p=>p.1 ∈ Ioc Ma (Ma+Na) ∧ p.2 ∈ Ioc Mb (Mb+Nb))

private theorem pairBox_eq_product (b : ℝ) (N : ℕ) (T : ℝ) (Ma Mb Na Nb : ℕ) :
    pairBox b N T Ma Mb Na Nb =
      (Ioc Ma (Ma+Na) ×ˢ Ioc Mb (Mb+Nb)).filter
        (fun p=>p.1.Prime ∧ p.2.Prime ∧ geom b N T p.1 p.2) := by
  ext p
  rcases p with ⟨m,n⟩
  constructor
  · intro h
    obtain ⟨hp,hbox⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hbox, (mem_realHalfProductPairs.mp hp)⟩
  · intro h
    obtain ⟨hbox,hp⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨mem_realHalfProductPairs.mpr hp,Finset.mem_product.mp hbox⟩

private theorem sum_offsets (M L : ℕ) (f : ℕ→ℂ) :
    (∑ j ∈ Ioc 0 L,f (M+j))=∑ n ∈ Ioc M (M+L),f n := by
  refine sum_bij (fun j _=>M+j) ?_ ?_ ?_ ?_
  · intro j hj
    have h := mem_Ioc.mp hj
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  · intro x hx y hy h
    omega
  · intro n hn
    have h := mem_Ioc.mp hn
    exact ⟨n-M,mem_Ioc.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro j hj
    rfl

/-- Direct equality of the actual character sum and the exact
row-interval character form used by the proved high-conductor estimate. -/
theorem pairBox_character_eq_interval (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (T : ℝ)
    (Ma Mb Na Nb : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (∑ p ∈ pairBox b N T Ma Mb Na Nb,χ ((p.1*p.2:ℕ):ZMod q)) =
      levelIntervalRow primeRow primeRow Ma Mb Na
        (fun m=>lo b N T m.toNat Mb Nb) (fun m=>hi b N T m.toNat Mb Nb) χ := by
  rw [pairBox_eq_product,sum_filter,sum_product]
  unfold levelIntervalRow
  have he := sum_Ioc_nat_eq_sum_Icc_int (Ma:ℤ) 0 Na (fun m => primeRow m * χ (m:ZMod q) * ∑ n ∈ Ioc (lo b N T m.toNat Mb Nb) (hi b N T m.toNat Mb Nb), primeRow ((Mb:ℤ)+n) * χ (((Mb:ℤ)+n):ZMod q))
  simp only [Nat.cast_zero,add_zero] at he
  push_cast at he ⊢
  rw [←he]
  conv_lhs =>
    rw [←sum_offsets Ma Na]
  apply sum_congr rfl
  intro i hi
  rw [←sum_offsets Mb Nb]
  have hgeom := window_eq_Ioc b hb N T (Ma+i) Mb Nb
  simp only [←Int.natCast_add,Int.toNat_natCast]
  rw [←hgeom]
  unfold window
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro j hj
  unfold primeRow
  simp only [Int.toNat_natCast]
  by_cases hm : (Ma+i).Prime <;> by_cases hn : (Mb+j).Prime <;>
    by_cases hg : geom b N T (Ma+i) (Mb+j) <;> simp [hm,hn,hg,map_mul]

/-- The physical-modulus high-conductor estimate specialized to the
actual unmodified prime-pair source in every box. -/
theorem actual_box_high_shell_le (b : ℝ) (hb : 0 ≤ b) (N : ℕ) (T : ℝ)
    (Ma Mb Na Nb Q D : ℕ) (hD : 2 ≤ D) :
    (∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
      ∑ χ ∈ (nonprincipalCharacters q).filter (fun χ=>D ≤ χ.conductor ∧ χ.conductor ≤ 2*D),
        ‖∑ p ∈ pairBox b N T Ma Mb Na Nb,χ ((p.1*p.2:ℕ):ZMod q)‖) ≤ conductorHarmonicFactor Q^2 *
        ((2*((Nat.log2 Nb+1:ℕ):ℝ)/(D:ℝ)) *
          (Real.sqrt (largeSieveBound Na (1/((2*D:ℕ):ℝ)^2)*(Na:ℝ)) *
           Real.sqrt (largeSieveBound Nb (1/((2*D:ℕ):ℝ)^2)*(Nb:ℝ)))) := by
  simp_rw [pairBox_character_eq_interval b hb N T Ma Mb Na Nb]
  exact levelShellMean_le primeRow primeRow Ma Mb Na Nb Q D hD
    (fun m=>lo b N T m.toNat Mb Nb) (fun m=>hi b N T m.toNat Mb Nb)
    (fun m _=>lo_le_hi b N T m.toNat Mb Nb)
    (fun m _=>hi_le_length b N T m.toNat Mb Nb)
    (fun m _=>primeRow_norm_le m) (fun m _=>primeRow_norm_le m)

end
end ImbalancedChen.P3BActualPairRowInterval
