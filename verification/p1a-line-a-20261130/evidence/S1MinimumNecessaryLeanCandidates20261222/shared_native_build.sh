#!/usr/bin/env bash
# Exact S1 lower-adaptor closure, staged development. Default is source-fetch only.
# Owner/dispatcher only: S1_MODE=build; optional pinned env S1_LEAN_BIN/S1_MATHLIB/S1_STAGE_PARENT.
set -euo pipefail
umask 077
REV=7cba376cb38d0b6c82dc7b43cd2be61d88fbd0f5
MATHLIB_REV=e4c91783ca8e6a7c693ae624ade32fd22d4e43c1
SOURCE_SHA=17d7520dfe0983cff5a213d9561bf032c7ae3a6f709c2d5a48aa5958b724bfdc
MANIFEST_SHA=7a716a6b99a58fccd81a2037f84e0f886a5fd2ff6af6f8e901665aa1e8a30423
MODE=${S1_MODE:-sources}
case "$MODE" in sources|build) ;; *) echo 'bad S1_MODE (sources/build)' >&2; exit 2;; esac
WORK=/Users/kazami_kei/Downloads/Slava
cd "$WORK"
STAGE=$(mktemp -d "${S1_STAGE_PARENT:-$WORK}/f031-s1-unpaired-30-XXXXXXXX")
printf 'S1_STAGE=%s\n' "$STAGE"
SRC="$STAGE/src"; OBJ="$STAGE/obj"; LOG="$STAGE/log"
mkdir -p "$SRC/ImbalancedChen" "$OBJ/ImbalancedChen" "$LOG"
TARGET=ImbalancedChen/P5S1UnpairedEventualAssembly
MOD=ImbalancedChen.P5S1UnpairedEventualAssembly
cat >"$STAGE/manifest" <<'S1_GIT_BLOBS'
9e28178171894a89410e2c223572bb5bf9e59efe  ImbalancedChen/QuotientChenFourPrime.lean
016d773d4a2878ac12febb58a54fd54853eeefda  ImbalancedChen/QuotientChenFourCounts.lean
604cb8a82ddd6d0b7aad074de4e8f622416f75ad  ImbalancedChen/QuotientChenInitialCounts.lean
3b0ef7080e16c947d7e33cca8d808dc1abddc6c9  ImbalancedChen/QuotientChenSwitchGeometry.lean
2c1fb260de50ec056a8af20a9bfa6d87f9a70cfa  ImbalancedChen/QuotientChenNinthSwitch.lean
57ae617b09bcdd1016189b3300f4618b0cfc07ef  ImbalancedChen/Counting.lean
a72337e02bbd29053795ee0ca80c7e20ce5adc10  ImbalancedChen/Multiplicity.lean
87ee7d72eff004f16da05171d11b1ad63db2846a  ImbalancedChen/QuotientChenWeightCases.lean
c7922b587de7b0af31d4be87a6b2c9bd3998e175  ImbalancedChen/CurrentChenPointwise.lean
3525cd4726a4df3bcd200a445ff04f4f478086fb  ImbalancedChen/CurrentChenPairedDeletion.lean
71988b67648fcbe079fe44b4b5fc1b54ec1d0c75  ImbalancedChen/QuotientChenPositiveBound.lean
16dd40557631c9bfc694a8ba3487223d76c45543  ImbalancedChen/RoughSquareException.lean
0d4746f37db6b3766d619ac4ee9e3b3b74ffce09  ImbalancedChen/QuotientChenSummedBridge.lean
68ae5967ecc28cf5698426f9ec870ce1da5ce254  ImbalancedChen/NormalizationGrowth.lean
d7e2d4a957b4647e259378f91e2a8c27c7d095c8  ImbalancedChen/SingularSeries.lean
2800f9c8fee478bb06bc4342aa6da853d3afef82  ImbalancedChen/PowerErrorBudget.lean
856c2ea470b4f76a230edc2168f4c4dbe6fcb1fb  ImbalancedChen/CurrentChenSummedBridge.lean
f5ad32f0351104a4ae7f5fdb19c4bdf3b324ff96  ImbalancedChen/QuotientChenElevenSum.lean
b60d9d8c580b55799634f3ff2df247c1e9523eea  ImbalancedChen/RationalPowers.lean
833dad30f9604b0c184e681f6ea7a1758b3fc65b  ImbalancedChen/OrderedBad.lean
8fe2d17180b175d32de0b4ad5177ebc542555e4a  ImbalancedChen/HalfProductGeometry.lean
361c7d6e012e4dafb093d4b96576e46e37c7bc31  ImbalancedChen/BadSourceLocalization.lean
8c467f23aa29f8490c861a51d680a2cf1dfa6fc9  ImbalancedChen/HalfProductSource.lean
a74006208533c186604905a33e935a5252034e29  ImbalancedChen/SieveSourceCoprimality.lean
3f478da9e7d9039e2b9a8fe3dfae85fd6432082a  ImbalancedChen/FiniteSieveModel.lean
2e9493cf31feaef3d7d5cd0b17f561491dacb88b  ImbalancedChen/CurvedRegionDiscrepancy.lean
d68ddf716663a58a7ceb6aaf7256b8175395e5d8  ImbalancedChen/CoprimeRecentering.lean
c0cd3f4ae975b42159033002b7004810f40a88bc  ImbalancedChen/ChenInitialPrimeSource.lean
f1c57933b7fcd4f4fff5bdf64a211543982cae2e  ImbalancedChen/ChenQuotientPrimeSource.lean
59e259fd376660af2a6209b00a68ed83794a3b87  ImbalancedChen/CurrentChenMeanLedger.lean
S1_GIT_BLOBS
cat >"$SRC/$TARGET.lean" <<'S1_LEAN_SOURCE'
import ImbalancedChen.CurrentChenMeanLedger
import Mathlib.Tactic.Linarith

/-!
Minimal S1 unpaired lower-ledger consumer, source candidate.
This is not a source for any analytic term estimate and it is not a new
real-exponent transfer. The public S1 chain must supply the eight genuine
count conclusions using the audited mathematical bridges.
-/

namespace ImbalancedChen.S1Unpaired

open Filter

noncomputable section

/-- E describes the selectors that are removed. False keeps all original rows. -/
def emptyDeletion : ℕ × ℕ → Prop := fun _ => False

/-- An actual oriented count supplier, not a density or a harmonic proxy. -/
def LowerActual (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    (c - ε) * singularNormalization N ≤ f N

def UpperActual (c : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    f N ≤ (c + ε) * singularNormalization N

/-- The starts already contain their 3:1 weighting; U7 alone has multiplicity 2. -/
def signedEndpoint
    (start u34 l5 l6 u7 u8 u9 u1011 : ℝ) : ℝ :=
  start + l5 + l6 - u34 - 2*u7 - u8 - u9 - u1011

/-- Assemble the physical empty-mask Chen lower count. The two externally
certified numeric budgets are used only here. No part of the signed arithmetic
estimates is replaced by a parameter of type "whole D12 lower bound". -/
theorem eventually_D12_lower_from_actual_unpaired_groups
    {c start u34 l5 l6 u7 u8 u9 u1011 rDensity rRealization : ℝ}
    (hDensity : 0 ≤ rDensity) (hRealization : 0 ≤ rRealization)
    (hCertifiedLedger : 4 * (c + rDensity + rRealization) ≤
      signedEndpoint start u34 l5 l6 u7 u8 u9 u1011)
    (hstart : LowerActual start (fun N => 3 * currentChenUpsilon1 N + currentChenUpsilon2 N))
    (h34 : UpperActual u34 (fun N => currentChenUpsilon3 N + currentChenUpsilon4 N))
    (h5 : LowerActual l5 currentChenUpsilon5)
    (h6 : LowerActual l6 (fun N => currentChenUpsilon6 N emptyDeletion))
    (h7 : UpperActual u7 currentChenUpsilon7)
    (h8 : UpperActual u8 currentChenUpsilon8)
    (h9 : UpperActual u9 currentChenUpsilon9)
    (h1011 : UpperActual u1011
      (fun N => currentChenUpsilon10 N + currentChenUpsilon11 N emptyDeletion)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
      (c - ε) * singularNormalization N ≤ (D12 N : ℝ) := by
  intro ε hε
  have hFour : 4 * c ≤ signedEndpoint start u34 l5 l6 u7 u8 u9 u1011 := by
    linarith only [hDensity, hRealization, hCertifiedLedger]
  have hδ : 0 < ε / 3 := by linarith
  filter_upwards [eventually_singularNormalization_pos,
    hstart (ε / 3) hδ, h34 (ε / 3) hδ, h5 (ε / 3) hδ, h6 (ε / 3) hδ,
    h7 (ε / 3) hδ, h8 (ε / 3) hδ, h9 (ε / 3) hδ, h1011 (ε / 3) hδ,
    eventually_currentChenPairedPrimeSum_sub_normalized_error_le_four_D12 ε hε]
    with N hHN hs hu34 hl5 hl6 hu7 hu8 hu9 hu1011 hcount
  intro hEven
  have hFourN := mul_le_mul_of_nonneg_right hFour hHN.le
  unfold signedEndpoint at hFourN
  have hc := hcount emptyDeletion
  rw [currentChenPairedPrimeSum_eq_upsilon] at hc
  have hs' : (start - ε / 3) * singularNormalization N ≤
      3 * currentChenUpsilon1 N + currentChenUpsilon2 N := hs hEven
  have hu34' : currentChenUpsilon3 N + currentChenUpsilon4 N ≤
      (u34 + ε / 3) * singularNormalization N := hu34 hEven
  have hl5' : (l5 - ε / 3) * singularNormalization N ≤
      currentChenUpsilon5 N := hl5 hEven
  have hl6' : (l6 - ε / 3) * singularNormalization N ≤
      currentChenUpsilon6 N emptyDeletion := hl6 hEven
  have hu7' : currentChenUpsilon7 N ≤ (u7 + ε / 3) * singularNormalization N := hu7 hEven
  have hu8' : currentChenUpsilon8 N ≤ (u8 + ε / 3) * singularNormalization N := hu8 hEven
  have hu9' : currentChenUpsilon9 N ≤ (u9 + ε / 3) * singularNormalization N := hu9 hEven
  have hu1011' : currentChenUpsilon10 N + currentChenUpsilon11 N emptyDeletion ≤
      (u1011 + ε / 3) * singularNormalization N := hu1011 hEven
  nlinarith only [hFourN, hc, hs', hu34', hl5', hl6', hu7', hu8', hu9', hu1011']

end

end ImbalancedChen.S1Unpaired
S1_LEAN_SOURCE
sha256() { shasum -a 256 "$1" | awk '{print $1}'; }
test "$(sha256 "$SRC/$TARGET.lean")" = "$SOURCE_SHA"
test "$(sha256 "$STAGE/manifest")" = "$MANIFEST_SHA"
test "$(wc -l < "$STAGE/manifest" | tr -d ' ')" = 30
while read -r gitblob path more; do
  test -z "${more:-}"
  case "$path" in ImbalancedChen/*.lean) ;; *) echo "invalid path $path" >&2; exit 3;; esac
  tmp="$SRC/$path.part"
  curl --fail --silent --show-error --location --connect-timeout 12 --max-time 30 --retry 1 \
    --output "$tmp" "https://raw.githubusercontent.com/UyNewNas/goldbach-formalization/$REV/$path"
  test "$(git hash-object --no-filters "$tmp")" = "$gitblob"
  mv "$tmp" "$SRC/$path"
  printf 'S1_SOURCE_BLOB %s %s\n' "$gitblob" "$path"
done < "$STAGE/manifest"
printf 'S1_SOURCE_COMPLETE rev=%s members=30 manifest=%s candidate=%s\n' "$REV" "$MANIFEST_SHA" "$SOURCE_SHA"
if [ "$MODE" = sources ]; then exit 0; fi
test "$(uname -m)" = arm64
LEAN_BIN="${S1_LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.0-rc1/bin/lean}"
case "$LEAN_BIN" in /*) ;; *) echo 'pin an absolute existing Lean toolchain' >&2; exit 4;; esac
test -x "$LEAN_BIN"
CHECKER="$(dirname "$LEAN_BIN")/leanchecker"
test -x "$CHECKER"
VERSION=$("$LEAN_BIN" --version)
printf 'S1_NATIVE_LEAN %s\n' "$VERSION"
case "$VERSION" in *'4.33.0-rc1'*aarch64*|*'4.33.0-rc1'*arm64*) ;; *) echo 'not the pinned native Lean toolchain' >&2; exit 5;; esac
MATHLIB="${S1_MATHLIB:-$WORK/mathlib}"
test "$(git -C "$MATHLIB" rev-parse HEAD)" = "$MATHLIB_REV"
git -C "$MATHLIB" diff --quiet HEAD -- Mathlib Mathlib.lean lakefile.lean lakefile.toml lake-manifest.json lean-toolchain
EXTERNAL="$MATHLIB/.lake/build/lib/lean"
test -r "$EXTERNAL/Mathlib/Tactic/Linarith.olean"
PKG_PATHS=$(python3 - "$MATHLIB" <<'S1_PACKAGE_CHECK'
import json, pathlib, subprocess, sys
m = pathlib.Path(sys.argv[1]).resolve()
man = json.loads((m / 'lake-manifest.json').read_text())
root = m / man.get('packagesDir', '.lake/packages')
paths = []
for p in man['packages']:
    if p['type'] != 'git' or not isinstance(p.get('rev'), str) or len(p['rev']) != 40:
        raise SystemExit('unrecognized Mathlib package pin: ' + repr(p))
    checkout = root / p['name']
    lib = checkout / '.lake/build/lib/lean'
    if not lib.is_dir():
        print('S1_MATHLIB_OPTIONAL_CACHE_ABSENT ' + str(lib), file=sys.stderr)
        continue
    rev = subprocess.check_output(['git', '-C', str(checkout), 'rev-parse', 'HEAD'], text=True).strip()
    if rev != p['rev']:
        raise SystemExit('wrong Mathlib package revision: ' + str(checkout))
    subprocess.run(['git', '-C', str(checkout), 'diff', '--quiet', 'HEAD', '--'], check=True)
    paths.append(str(lib))
print(':'.join(paths))
S1_PACKAGE_CHECK
)
export LEAN_PATH="$OBJ:$EXTERNAL${PKG_PATHS:+:$PKG_PATHS}"
printf 'S1_MATHLIB_SOURCE_AND_CACHE_PRESENT %s %s\n' "$MATHLIB" "$MATHLIB_REV"
cd "$SRC"
while read -r gitblob path; do
  base=${path#ImbalancedChen/}; base=${base%.lean}
  printf 'S1_DEP_START %s\n' "$base"
  if { time -p "$LEAN_BIN" -o "$OBJ/ImbalancedChen/$base.olean" "$path"; } >"$LOG/$base.log" 2>&1; then
    printf 'S1_DEP_FINISH %s %s\n' "$base" "$(sha256 "$OBJ/ImbalancedChen/$base.olean")"
  else
    tail -n 80 "$LOG/$base.log" >&2; exit 6
  fi
done < "$STAGE/manifest"
# Both small source candidates share this exact verified 30-module native cache.
target2=ImbalancedChen/P5S1ActualMarkedCutoff
url2=https://raw.githubusercontent.com/UyNewNas/goldbach-formalization/3ba1786f0ba6f06f49ec1903e07fdd7f561f86ce/verification/p1a-line-a-20261130/evidence/S1MinimumNecessaryLeanCandidates20261222/P5S1ActualMarkedCutoff.lean
curl --fail --silent --show-error --location --connect-timeout 12 --max-time 30 --retry 1 --output "$SRC/$target2.lean.part" "$url2"
test "$(git hash-object --no-filters "$SRC/$target2.lean.part")" = f8f0c869de4a0048d9eda8bf0d553b02d809efcd
test "$(sha256 "$SRC/$target2.lean.part")" = b824e761b2d74cc185703256cae1528b963867e9ee093c898232271f789dc655
mv "$SRC/$target2.lean.part" "$SRC/$target2.lean"
ret=0
verify_target() {
  local target="$1" mod="$2"; shift 2
  local name="${target#ImbalancedChen/}"
  printf 'S1_TARGET_START %s\n' "$name"
  if ! { /usr/bin/time -l "$LEAN_BIN" -DwarningAsError=true -o "$OBJ/$target.olean" "$target.lean"; } >"$LOG/$name.strict.log" 2>&1; then
    tail -n 100 "$LOG/$name.strict.log" >&2; printf 'S1_TARGET_STRICT_FAIL %s\n' "$name"; return 7
  fi
  tail -n 25 "$LOG/$name.strict.log"
  if ! "$CHECKER" --verbose "$mod" >"$LOG/$name.stock.log" 2>&1; then
    tail -n 100 "$LOG/$name.stock.log" >&2; printf 'S1_TARGET_STOCK_FAIL %s\n' "$name"; return 8
  fi
  local audit="$SRC/${name}Audit.lean"
  printf 'import %s\n' "$mod" >"$audit"
  for decl in "$@"; do printf '#check %s\n#print axioms %s\n' "$decl" "$decl" >>"$audit"; done
  if ! "$LEAN_BIN" -DwarningAsError=true "$audit" >"$LOG/$name.axioms.log" 2>&1; then cat "$LOG/$name.axioms.log" >&2; return 9; fi
  cat "$LOG/$name.axioms.log"
  for decl in "$@"; do
    grep -Fx -e "'$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" -e "'$decl' does not depend on any axioms" "$LOG/$name.axioms.log" >/dev/null || {
      # Permit a verified subset, but reject any unrecognized project axiom.
      line=$(grep -F "'$decl' depends on axioms:" "$LOG/$name.axioms.log" || true)
      [ -n "$line" ] || return 9
      python3 -c 'import sys; a=sys.argv[1].split("depends on axioms:",1)[1].strip(); assert a.startswith("[") and a.endswith("]"); assert set(x.strip() for x in a[1:-1].split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"}' "$line" || return 9
    }
  done
  printf 'S1_TARGET_STRICT_STOCK_AXIOMS_PASS %s olean=%s stock_log=%s\n' "$name" "$(sha256 "$OBJ/$target.olean")" "$(sha256 "$LOG/$name.stock.log")"
}
verify_target "$TARGET" "$MOD" ImbalancedChen.S1Unpaired.eventually_D12_lower_from_actual_unpaired_groups || ret=1
verify_target "$target2" ImbalancedChen.P5S1ActualMarkedCutoff ImbalancedChen.P5S1ActualMarkedCutoff.card_sifted_eq_add_strip ImbalancedChen.P5S1ActualMarkedCutoff.mul_mem_quotient_iff ImbalancedChen.P5S1ActualMarkedCutoff.card_strip_eq_sum_children ImbalancedChen.P5S1ActualMarkedCutoff.marked_exact_buchstab_split ImbalancedChen.P5S1ActualMarkedCutoff.marked_weak_cutoff_of_strict || ret=1
printf 'S1_SHARED_STAGE_FINISH %s ret=%s\n' "$STAGE" "$ret"
exit "$ret"
