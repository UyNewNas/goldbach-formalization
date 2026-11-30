import ImbalancedChen.P3BSubhalfHighShellPayment
import ImbalancedChen.ActualUpperCountingInputs

/-! Exact dyadic partition of the original sharp pair region; high
conductors of every physical modulus are covered by their actual
primitive-conductor shell. No smoothed or enlarged source is used. -/
namespace ImbalancedChen.P3BSubhalfHighGlobal
noncomputable section
open Classical Finset Filter AnalyticNumberTheory.LargeSieve
open scoped BigOperators Topology
open P3BActualPairRowInterval P3BSubhalfHighShellScalar

def dyadic (i : ℕ) : ℕ := 2^i

def box (b : ℝ) (N : ℕ) (T : ℝ) (i : ℕ×ℕ) : Finset (ℕ×ℕ) :=
  pairBox b N T (dyadic i.1) (dyadic i.2) (dyadic i.1) (dyadic i.2)

def boxBank (b : ℝ) (N : ℕ) (T : ℝ) : Finset (ℕ×ℕ) :=
  (range (N.log2+1) ×ˢ range (N.log2+1)).filter (fun i => (box b N T i).Nonempty)

private theorem right_closed_iff {p i : ℕ} (hp : 2 ≤ p) :
    (p-1).log2=i ↔ p ∈ Ioc (dyadic i) (dyadic i+dyadic i) := by
  rw [Nat.log2_eq_iff (by omega),mem_Ioc]
  unfold dyadic
  rw [pow_succ]
  omega

private theorem log2_mono_of_le {m n : ℕ} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) h

private def pairIndex (p : ℕ×ℕ) : ℕ×ℕ := ((p.1-1).log2,(p.2-1).log2)

private theorem mem_box_iff {b T : ℝ} {N : ℕ} {p i : ℕ×ℕ} :
    p ∈ box b N T i ↔ p ∈ realHalfProductPairs b N T ∧ pairIndex p=i := by
  rcases p with ⟨m,n⟩
  rcases i with ⟨j,k⟩
  constructor
  · intro hp
    obtain ⟨hsource,hm,hn⟩ := mem_filter.mp hp
    have hs := mem_realHalfProductPairs.mp hsource
    exact ⟨hsource,Prod.ext ((right_closed_iff hs.1.two_le).mpr hm)
      ((right_closed_iff hs.2.1.two_le).mpr hn)⟩
  · rintro ⟨hp,hi⟩
    have hs := mem_realHalfProductPairs.mp hp
    exact mem_filter.mpr ⟨hp,(right_closed_iff hs.1.two_le).mp (congrArg Prod.fst hi),
      (right_closed_iff hs.2.1.two_le).mp (congrArg Prod.snd hi)⟩

private theorem index_mem_bank {b T : ℝ} {N : ℕ} {p : ℕ×ℕ}
    (hp : p ∈ realHalfProductPairs b N T) : pairIndex p ∈ boxBank b N T := by
  have h := P4BLabelledPairDictionary.pair_coordinates_le hp
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (log2_mono_of_le ((Nat.sub_le _ _).trans h.1))),
    mem_range.mpr (Nat.lt_succ_of_le
    (log2_mono_of_le ((Nat.sub_le _ _).trans h.2)))⟩,?_⟩
  exact ⟨p,mem_box_iff.mpr ⟨hp,rfl⟩⟩

/-- The pair bank is an exact partition, not merely an upper cover. -/
theorem sum_pairs_eq_sum_boxes {F : Type*} [AddCommMonoid F]
    (b : ℝ) (N : ℕ) (T : ℝ) (f : ℕ×ℕ→F) :
    (∑ p ∈ realHalfProductPairs b N T,f p)=
      ∑ i ∈ boxBank b N T,∑ p ∈ box b N T i,f p := by
  symm
  have h := sum_fiberwise_of_maps_to (s:=realHalfProductPairs b N T)
    (t:=boxBank b N T) (g:=pairIndex) (fun p hp=>index_mem_bank hp) f
  rw [←h]
  apply sum_congr rfl
  intro i hi
  congr 1
  ext p
  rw [mem_filter]
  exact mem_box_iff

theorem boxBank_card_le (b : ℝ) (N : ℕ) (T : ℝ) :
    (boxBank b N T).card ≤ (N.log2+1)^2 := by
  unfold boxBank
  exact (card_filter_le _ _).trans_eq (by rw [card_product,card_range,pow_two])

/-- The nonempty actual boxes have both power floors and full product
at most N, derived from the literal sharp geometry. -/
theorem boxBank_geometry {b T a : ℝ} {N : ℕ} (hb : 0<b) (hT : 0<T)
    (hfloor : 2*(N:ℝ)^a ≤ T^(b/(1+b))) {i : ℕ×ℕ} (hi : i ∈ boxBank b N T) :
    (N:ℝ)^a ≤ dyadic i.1 ∧ (N:ℝ)^a ≤ dyadic i.2 ∧
    (dyadic i.1:ℝ)*dyadic i.2 ≤ N ∧ dyadic i.1 ≤ N ∧ dyadic i.2 ≤ N := by
  obtain ⟨p,hp⟩ := (mem_filter.mp hi).2
  obtain ⟨hsource,hindex⟩ := mem_box_iff.mp hp
  have hc := P4BLabelledPairDictionary.pair_coordinates_le hsource
  rcases p with ⟨m,n⟩
  obtain ⟨hm,hn,hmn,hbad,hcut,hprod⟩ := mem_realHalfProductPairs.mp hsource
  have hrough := prime_halfProduct_rpow_lt_factors hb hT hm hn hbad hmn hcut
  obtain ⟨_,hmb,hnb⟩ := mem_filter.mp hp
  have hmb' := mem_Ioc.mp hmb
  have hnb' := mem_Ioc.mp hnb
  have hmR : (m:ℝ) ≤ 2*(dyadic i.1:ℝ) := by
    exact_mod_cast (show m ≤ 2*dyadic i.1 by omega)
  have hnR : (n:ℝ) ≤ 2*(dyadic i.2:ℝ) := by
    exact_mod_cast (show n ≤ 2*dyadic i.2 by omega)
  refine ⟨by linarith [hfloor.trans_lt hrough.1],by linarith [hfloor.trans_lt hrough.2],?_,
    hmb'.1.le.trans hc.1,hnb'.1.le.trans hc.2⟩
  exact_mod_cast (Nat.mul_le_mul hmb'.1.le hnb'.1.le).trans hprod

def highCut (A N : ℕ) : ℕ := max 2 ⌈Real.log (N:ℝ)^(A+8)⌉₊

def shellBank (Q R : ℕ) : Finset ℕ :=
  (range (Q.log2+1)).filter (fun i=>2 ≤ dyadic i ∧ dyadic i ≤ Q ∧ R ≤ 2*dyadic i)

def highChars (q R : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (nonprincipalCharacters q).filter (fun χ=>R<χ.conductor)

def shellChars (q i : ℕ) : Finset (DirichletCharacter ℂ q) :=
  (nonprincipalCharacters q).filter (fun χ=>dyadic i ≤ χ.conductor ∧ χ.conductor ≤ 2*dyadic i)

private theorem high_index_mem {q Q R : ℕ} (hq : q ∈ Icc 1 Q) (hR : 2 ≤ R)
    {χ : DirichletCharacter ℂ q} (hχ : χ ∈ highChars q R) :
    χ.conductor.log2 ∈ shellBank Q R := by
  have hd : R<χ.conductor := (mem_filter.mp hχ).2
  have hd0 : χ.conductor≠0 := by omega
  have hdq := Nat.le_of_dvd (mem_Icc.mp hq).1 χ.conductor_dvd_level
  have hlow : 2 ≤ dyadic χ.conductor.log2 := by
    have hh := Nat.lt_log2_self (n:=χ.conductor)
    rw [pow_succ] at hh
    unfold dyadic
    by_contra h
    have : 2^χ.conductor.log2 ≤ 1 := by omega
    omega
  have hhi : dyadic χ.conductor.log2 ≤ χ.conductor := Nat.log2_self_le hd0
  have htwo : χ.conductor<2*dyadic χ.conductor.log2 := by
    have hh := Nat.lt_log2_self (n:=χ.conductor)
    simpa [dyadic,pow_succ,mul_comm] using hh
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (log2_mono_of_le
    (hdq.trans (mem_Icc.mp hq).2))),hlow,hhi.trans (hdq.trans (mem_Icc.mp hq).2),?_⟩
  omega

private theorem high_index_in_shell {q R : ℕ} {χ : DirichletCharacter ℂ q}
    (hχ : χ ∈ highChars q R) :
    χ ∈ shellChars q χ.conductor.log2 := by
  have h := mem_filter.mp hχ
  have hd0 : χ.conductor≠0 := by omega
  refine mem_filter.mpr ⟨h.1,Nat.log2_self_le hd0,?_⟩
  have hh := Nat.lt_log2_self (n:=χ.conductor)
  simpa [dyadic,pow_succ,mul_comm] using hh.le

/-- High conductors are covered once by their assigned dyadic index.
The shell estimate can include more characters at an endpoint, since
the moment is nonnegative. -/
theorem high_chars_le_shells (q Q R : ℕ) (hq : q ∈ Icc 1 Q) (hR : 2 ≤ R)
    (f : DirichletCharacter ℂ q→ℝ) (hf : ∀ χ,0 ≤ f χ) :
    (∑ χ ∈ highChars q R,f χ) ≤ ∑ i ∈ shellBank Q R,∑ χ ∈ shellChars q i,f χ := by
  rw [←sum_fiberwise_of_maps_to (s:=highChars q R) (t:=shellBank Q R)
    (g:=fun χ=>χ.conductor.log2) (fun χ hχ=>high_index_mem hq hR hχ) f]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum_of_subset_of_nonneg
  · intro χ hχ
    obtain ⟨h1,h2⟩ := mem_filter.mp hχ
    rw [←h2]
    exact high_index_in_shell h1
  · exact fun χ _ _=>hf χ

def highMoment (b : ℝ) (N : ℕ) (T : ℝ) (Q R : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
    ∑ χ ∈ highChars q R,‖∑ p ∈ realHalfProductPairs b N T,χ ((p.1*p.2:ℕ):ZMod q)‖

private def shellMoment (b : ℝ) (N : ℕ) (T : ℝ) (Q : ℕ) (i : ℕ×ℕ) (j : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
    ∑ χ ∈ shellChars q j,‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖

theorem highMoment_le_sum_shells (b : ℝ) (N : ℕ) (T : ℝ) (Q R : ℕ) (hR : 2 ≤ R) :
    highMoment b N T Q R ≤ ∑ i ∈ boxBank b N T,∑ j ∈ shellBank Q R,shellMoment b N T Q i j := by
  unfold highMoment
  calc
    _ ≤ ∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
        ∑ χ ∈ highChars q R,∑ i ∈ boxBank b N T,
          ‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖ := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ hχ
      rw [sum_pairs_eq_sum_boxes]
      exact norm_sum_le _ _
    _ = ∑ i ∈ boxBank b N T,∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
        ∑ χ ∈ highChars q R,‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖ := by
      simp only [mul_sum]
      calc
        _ = ∑ q ∈ Icc 1 Q,∑ i ∈ boxBank b N T,∑ χ ∈ highChars q R,
            (q.totient:ℝ)⁻¹*‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖ := by
          apply sum_congr rfl
          intro q _
          rw [sum_comm]
        _ = _ := sum_comm
    _ ≤ ∑ i ∈ boxBank b N T,∑ q ∈ Icc 1 Q,(q.totient:ℝ)⁻¹ *
        ∑ j ∈ shellBank Q R,∑ χ ∈ shellChars q j,
          ‖∑ p ∈ box b N T i,χ ((p.1*p.2:ℕ):ZMod q)‖ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_left (high_chars_le_shells q Q R hq hR _ (fun _=>norm_nonneg _)) (by positivity)
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      unfold shellMoment
      simp only [mul_sum]
      exact sum_comm

private theorem log2_height_le {N : ℕ} (hn : 2 ≤ N) (hl : 1 ≤ Real.log (N:ℝ)) :
    ((N.log2+1:ℕ):ℝ) ≤ 3*Real.log (N:ℝ) := by
  push_cast
  linarith [natLog2_cast_le_two_log hn]

/-- Global high-conductor payment with the original actual source, all
dyadic boxes, all high conductors, and one threshold independent of Q. -/
theorem eventually_highMoment_le (A : ℕ) (b kappa : ℝ) (hb : 0<b) (hk : kappa<1) :
    ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, (Q:ℝ) ≤ (N:ℝ)^(191/384:ℝ) →
      highMoment b N (manuscriptHalfProductCutoff kappa N) Q (highCut A N) ≤ 324000*(N:ℝ)/Real.log (N:ℝ)^A := by
  let a := (1-kappa)*(b/(1+b))/2
  have ha : 0<a := by dsimp [a]; exact half_pos (mul_pos (sub_pos.mpr hk) (div_pos hb (by linarith)))
  have hgrow : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hgap : ∀ᶠ N : ℕ in atTop, 2 ≤ (N:ℝ)^(1-191/384:ℝ) :=
    ((tendsto_rpow_atTop (show 0<(1-191/384:ℝ) by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hlog : ∀ᶠ N : ℕ in atTop, 1 ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_actual_shell_log_saving (A+3) a ha,hgrow,hgap,hlog,eventually_ge_atTop (2:ℕ)]
    with N hpay hpow hgapN hl hn
  intro Q hQ
  let T := manuscriptHalfProductCutoff kappa N
  let R := highCut A N
  let L := Real.log (N:ℝ)
  have hN0 : (0:ℝ)<N := by positivity
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hT : 0<T := mul_pos (by norm_num) (Real.rpow_pos_of_pos hN0 _)
  have hR : 2 ≤ R := le_max_left _ _
  have hqN : Q ≤ N := by
    have hqR : (Q:ℝ) ≤ (N:ℝ) := hQ.trans (by
      calc
        _ ≤ (N:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = _ := Real.rpow_one _)
    exact_mod_cast hqR
  have h2Q : 2*Q ≤ N := by
    have h := mul_le_mul hQ hgapN (by norm_num) (by positivity)
    rw [←Real.rpow_add hN0,show (191/384:ℝ)+(1-191/384)=1 by ring,Real.rpow_one] at h
    exact_mod_cast (show (2:ℝ)*Q ≤ N by simpa only [mul_comm] using h)
  have hfloor : 2*(N:ℝ)^a ≤ T^(b/(1+b)) := by
    have he : 0 ≤ b/(1+b) := (div_pos hb (by linarith)).le
    have hT0 : (N:ℝ)^(1-kappa) ≤ T := by
      dsimp [T,manuscriptHalfProductCutoff]
      linarith [Real.rpow_nonneg hN0.le (1-kappa)]
    calc
      _ ≤ (N:ℝ)^a*(N:ℝ)^a := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (N:ℝ)^((1-kappa)*(b/(1+b))) := by
        rw [←Real.rpow_add hN0]
        congr 1
        dsimp [a]
        ring
      _ = ((N:ℝ)^(1-kappa))^(b/(1+b)) := Real.rpow_mul hN0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hT0 he
  have hRlog : L^(A+8) ≤ (R:ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈L^(A+8)⌉₊))
  have hsingle (i : ℕ×ℕ) (hi : i ∈ boxBank b N T) (j : ℕ) (hj : j ∈ shellBank Q R) :
      shellMoment b N T Q i j ≤ 12000*(N:ℝ)/L^(A+3) := by
    obtain ⟨hu,hv,huv,huN,hvN⟩ := boxBank_geometry hb hT hfloor hi
    obtain ⟨_,hd,hdQ,hRd⟩ := mem_filter.mp hj
    have hdl : L^(A+3+5) ≤ 2*(dyadic j:ℝ) := by
      rw [show A+3+5=A+8 by omega]
      exact hRlog.trans (by exact_mod_cast hRd)
    exact hpay b T (dyadic i.1) (dyadic i.2) Q (dyadic j) hb.le hd
      ((Nat.mul_le_mul_left 2 hdQ).trans h2Q) hvN hqN hdQ hQ hu hv huv hdl
  have hH := log2_height_le hn hl
  have hcardB : ((boxBank b N T).card:ℝ) ≤ (3*L)^2 := by
    calc
      _ ≤ ((N.log2+1:ℕ):ℝ)^2 := by exact_mod_cast boxBank_card_le b N T
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hH _
  have hcardS : ((shellBank Q R).card:ℝ) ≤ 3*L := by
    have hc : (shellBank Q R).card ≤ N.log2+1 := by
      calc
        _ ≤ Q.log2+1 := (card_filter_le _ _).trans_eq (card_range _)
        _ ≤ _ := by have := log2_mono_of_le hqN; omega
    exact (show ((shellBank Q R).card:ℝ) ≤ ((N.log2+1:ℕ):ℝ) by exact_mod_cast hc).trans hH
  apply (highMoment_le_sum_shells b N T Q R hR).trans
  calc
    _ ≤ ∑ i ∈ boxBank b N T,∑ j ∈ shellBank Q R,12000*(N:ℝ)/L^(A+3) :=
      sum_le_sum fun i hi=>sum_le_sum fun j hj=>hsingle i hi j hj
    _ = ((boxBank b N T).card:ℝ)*((shellBank Q R).card:ℝ)*(12000*(N:ℝ)/L^(A+3)) := by
      simp only [sum_const,nsmul_eq_mul]
      ring
    _ ≤ (3*L)^2*(3*L)*(12000*(N:ℝ)/L^(A+3)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hcardB hcardS (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      have hL0 : 0<L := by linarith
      rw [pow_add]
      field_simp [hL0.ne'] <;> ring

end
end ImbalancedChen.P3BSubhalfHighGlobal
