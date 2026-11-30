import ImbalancedChen.P2HistoricSieveCertifiedPrefix

/-! Bounded local certificates for the original Q80 recurrence.
Only the nonconstant part after 2*g is stored, in blocks of 64.
The checker compares each literal node with the original update. -/
namespace ImbalancedChen.P2HistoricSieveBlockCertificate

open P2HistoricSieveTableSemantics P2HistoricSieveCertifiedPrefix

def blockNode (g : ℕ) (bank : ℕ → Array HistoricNode) (i : ℕ) : HistoricNode :=
  if i ≤ 2 * g then initial else
    let k := i - (2 * g + 1)
    ((bank (k / 64))[k % 64]?).getD initial

def checkBlock (g : ℕ) (bank : ℕ → Array HistoricNode) (b : ℕ) : Bool :=
  (List.range 64).all fun k =>
    let i := 2 * g + 1 + 64 * b + k
    decide (blockNode g bank i = update g i (blockNode g bank))

theorem checkedBlock_step {g b k : ℕ} {bank : ℕ → Array HistoricNode}
    (h : checkBlock g bank b = true) (hk : k < 64) :
    blockNode g bank (2*g+1+64*b+k) =
      update g (2*g+1+64*b+k) (blockNode g bank) := by
  exact of_decide_eq_true ((List.all_eq_true.mp h) k (List.mem_range.mpr hk))

/-- A sequence of independently checked blocks certifies precisely the
historical prefix, including all delayed dependencies of each node. -/
theorem table_matches_checkedBlocks {g maximum blocks : ℕ} (hg : 0 < g)
    (hmax : 2*g + 64*blocks ≤ maximum*g)
    (bank : ℕ → Array HistoricNode)
    (hblocks : ∀ b < blocks, checkBlock g bank b = true)
    {i : ℕ} (hi : i ≤ 2*g + 64*blocks) :
    blockNode g bank i = table g maximum i := by
  apply table_matches_prefix hg hmax (blockNode g bank)
    (by simp [blockNode]) _ hi
  intro j _ hj
  by_cases h : j ≤ 2*g
  · simp [blockNode, update, h]
  · let b := (j - (2*g+1)) / 64
    let k := (j - (2*g+1)) % 64
    have hb : b < blocks := by dsimp [b]; omega
    have hk : k < 64 := Nat.mod_lt _ (by decide)
    have he : j = 2*g+1+64*b+k := by dsimp [b,k]; omega
    rw [he]
    exact checkedBlock_step (hblocks b hb) hk

end ImbalancedChen.P2HistoricSieveBlockCertificate
