# G3 S1 seed ancestor — stop/recovery checkpoint, 2026-12-10

Base 9099f8a7ae8e7c756c3e5f57bc1e21e23ca624ac. BLOCKED_RUNTIME / NOT_ACCEPTED. Second distinct attempt at necessary old4 exponent dictionary (first combined Old4Exponent exit 124; second independent seed import exit 124). Task 21efc689199149ee8c1a6989498c0339, exit 124, elapsed 146.915s, no axiom report. Source SHA256 92e1aedaebd2551a92545efeabe4cb3ec1cd8f6ba6cbdab1cfa210334580938e; original source blob fde349120fa6a7a8e7a4ca6150bdbd5fdc85beaa. Dominant system time consistent with runtime/import bottleneck, root cause not established. No proof failure established. Stop repeated same-worker replays; preserve all accepted objects. Alternate Workspace Compile 27f68009 read-only system_info returned UNAVAILABLE / SSE 429, no alternative compile started. Do not cancel unrelated jobs or change C/G19. No new theorem, no F/S1 closure.

```text
b81ca51a22b79d70c23905e305cc7485ce5be05d7d9d4e6a7f110c3cd94000d4  /workspace/c-f086-enhanced-seed-positive-base-20261209/lib/ImbalancedChen/FirstExitHistoricalLevels.olean
AVAILABLE_KIB=19058096
REPLAY=/workspace/g3-s1-seed-ancestor-20261210.7oHHWz/SeedAncestor.lean
92e1aedaebd2551a92545efeabe4cb3ec1cd8f6ba6cbdab1cfa210334580938e  /workspace/g3-s1-seed-ancestor-20261210.7oHHWz/SeedAncestor.lean
Command exited with non-zero status 124
WALL=145.94 USER=8.38 SYS=131.15 RSS=5617656 MAJFAULT=5411

```

## Exact restart conditions
- Compatible worker with Lean 4.33.0-rc1 (62eed1db4d67327ec8120be05f1a1b0847d74561), original dependency revision and complete compatible cached import closure, or concrete recovery of the previous worker. Prior original provider hashes d0844991fc57e7dc64bc9155b2b36ac23e9ede8a6c791e63dfe0dd9d68f5b859 and b81ca51a22b79d70c23905e305cc7485ce5be05d7d9d4e6a7f110c3cd94000d4. Check compatibility/provenance before acceptance, not merely matching toolchain.
- Execute only independent seed source; require original source hash, exit 0, complete standard-only axiom report, object hash, SEED_ANCESTOR_PASS. Local portable command below is prepared but not executed on WSL or alternate worker. It assumes already available compatible dependency cache. Missing providers stop immediately; do not launch full build.
- Then exact original causal tuple dictionary (not coarse residual namespace), exponent4 and old4_exponent_on_fifth_cell. Full original module and independent kernel review remain open.

```bash
set -euo pipefail
# Run from existing line-A project, using compatible prebuilt original objects only.
# No lake build, no shared-root edits. Optional: export PROVIDER_ROOT to compatible lib/lean.
test -f lean-toolchain
test -d .lake/packages
provider="${PROVIDER_ROOT:-.lake/build/lib/lean}"
for m in P1CoarseFirstCubeFallbackMargin FirstExitHistoricalLevels; do
  test -s "$provider/ImbalancedChen/$m.olean" || { echo "MISSING_PROVIDER $m"; exit 31; }
  sha256sum "$provider/ImbalancedChen/$m.olean"
done
d=$(mktemp -d "${TMPDIR:-/tmp}/g3-s1-seed-ancestor.XXXXXX")
cat > "$d/SeedAncestor.lean" <<'LEAN'
import ImbalancedChen.P1CoarseFirstCubeFallbackMargin
import ImbalancedChen.FirstExitHistoricalLevels
namespace ImbalancedChen.P1OriginalVariableFourthContinuation
noncomputable section
open scoped Classical BigOperators
open HistoricalThirdCoarse VariableEnvelope
def seedExponent (e chi : ℝ) (m : ℕ) (omega N : ℝ) (history : List ℕ) : ℝ :=
  P1CoarseFirstCubeFallbackMargin.effectiveExponent e chi m omega N (rosserAncestor 3 history)

theorem seedExponent_ancestor_four (e chi : ℝ) (m : ℕ) (omega N : ℝ)
    (history : List ℕ) :
    seedExponent e chi m omega N (rosserAncestor 4 history) =
      seedExponent e chi m omega N history := by
  unfold seedExponent
  rw [rosserAncestor_nested 3 4 (by omega)]
#print axioms seedExponent_ancestor_four
end
end ImbalancedChen.P1OriginalVariableFourthContinuation
LEAN
echo "REPLAY=$d/SeedAncestor.lean"
sha256sum "$d/SeedAncestor.lean"
test "$(sha256sum "$d/SeedAncestor.lean" | cut -d' ' -f1)" = 92e1aedaebd2551a92545efeabe4cb3ec1cd8f6ba6cbdab1cfa210334580938e
lake env lean --version
export LEAN_PATH="$d:$provider:$(find -L .lake/packages -maxdepth 5 -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')"
# Use lean directly to avoid lake env reordering provider root. Existing toolchain only.
 /usr/bin/time -f 'WALL=%e USER=%U SYS=%S RSS=%M MAJFAULT=%F' timeout 145s lean -j1 --root="$d" -o "$d/SeedAncestor.olean" "$d/SeedAncestor.lean"
sha256sum "$d/SeedAncestor.olean"
echo SEED_ANCESTOR_PASS
```
