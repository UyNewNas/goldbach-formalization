#!/usr/bin/env bash
# F041.M.pde only: isolated MathlibNt repair; do not touch donor libraries.
set -euo pipefail
base=/workspace/f041-v4-M-conformal-20261213.LobDnU
old="$base/native-overlay-r3.rQkOzV"
receipt=/workspace/b-f041-actual-basis-20261209.hOGspV/parent-lean-path.txt
echo '402c89b218be8d001cafb1a4ac56f0f4d787dbaca9756e13475af3d1a1ecfd47  '"$receipt" | sha256sum -c -
out=$(mktemp -d "$base/native-consumer-r6.XXXXXX")
echo "R6_OUTPUT=$out"
export out receipt
python3 - <<'PY'
import os,re,hashlib,json
from pathlib import Path
receipt=Path(os.environ['receipt'])
out=Path(os.environ['out'])
raw=receipt.read_text()
# LEAN_PATH may be colon-separated, newline-terminated, or contain joined lines.
roots=list(dict.fromkeys(x.strip() for x in re.split(r'[:\r\n]+',raw) if x.strip()))
migration=Path('/workspace/p2-migration-20261207/restored/fs')
chosen={}
records=[]
conflicts=[]
def digest(p):
    with p.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
for root in roots:
    p=Path(root)
    # Only try the identical path in the documented relocation tree.
    variants=[p]
    if p.is_absolute() and str(p).startswith('/workspace/') and not str(p).startswith(str(migration)+'/'):
        variants.append(migration / str(p).lstrip('/'))
    for q in variants:
        prefix=q/'MathlibNt'
        if not prefix.is_dir(): continue
        seen=set()
        for here,dirs,files in os.walk(prefix,followlinks=True):
            real=Path(here).resolve()
            if real in seen:
                dirs[:]=[]
                continue
            seen.add(real)
            dirs.sort()
            for name in sorted(files):
                if not name.endswith(('.olean','.ilean','.olean.private','.olean.server','.ir')): continue
                src=Path(here)/name
                if not src.is_file(): continue
                rel=src.relative_to(q)
                key=str(rel)
                sha=digest(src)
                if key in chosen:
                    if chosen[key]['sha256']!=sha:
                        conflicts.append({'relative':key,'first':chosen[key],'other':str(src),'other_sha256':sha})
                    continue
                dst=out/rel
                dst.parent.mkdir(parents=True,exist_ok=True)
                dst.symlink_to(src.resolve())
                record={'relative':key,'sha256':sha,'source':str(src),'resolved':str(src.resolve()),'receipt_root':root,'relocated':q!=p}
                chosen[key]=record
                records.append(record)
        # First usable variant of each historical root wins.
        if any(x['receipt_root']==root for x in records): break
manifest={'receipt_sha256':digest(receipt),'parsed_roots':roots,'objects':records,'conflicts':conflicts}
(out/'mathlibnt-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
n=sum(x['relative'].endswith('.olean') for x in records)
print('MathlibNt .olean count',n,'conflicts',len(conflicts))
if not n: raise SystemExit('BLOCKED: no physical MathlibNt objects in pinned roots or exact relocated paths')
# A conflicting dependency must not be silently selected.
if conflicts: raise SystemExit('BLOCKED: differing object hashes; inspect manifest before selecting a provider')
PY
cd "$out"
sha256sum mathlibnt-manifest.json
for pair in \
  '9cb87dd7c3ec641c28e7fc42565832c70529671b054b5d2b7a9942f9354ed254 V4MaassNativeChart.olean' \
  'fd44b74956836ee708ec32571db49aa60336423e046cc1d15a1cb1996f921ff4 V4MaassChartLaplacian.olean' \
  'ab76b992d9efbaf0cc177983e28123909ee3dd6a8137b59d8411a408e3a6e244 V4MaassNativePDE.olean' \
  '4bbe3e9dec9daa622dc3c25864372ebbfa3d50c2c30cf866889c995b27051fc7 V4MaassNativeConsumer.lean' \
  'eab0d03eef024e32beef751996aa06ab90e5310278c2bd10b96708d7327d81ce ImbalancedChen/Part3ActualQuotientMaassPeriod.olean'; do
  read -r hash rel <<<"$pair"
  printf '%s  %s\n' "$hash" "$old/$rel" | sha256sum -c -
done
cp "$old/V4MaassNativeConsumer.lean" .
ml=/workspace/.f030-mathlib-cache-20261213/mathlib4
export LEAN_PATH="$out:$old:$ml/.lake/build/lib/lean"
for pkg in LeanSearchClient Qq aesop batteries importGraph plausible proofwidgets; do
  export LEAN_PATH="$LEAN_PATH:$ml/.lake/packages/$pkg/.lake/build/lib/lean"
done
export LEAN_PATH="$LEAN_PATH:$base:$base/actual-transfer-v4:/workspace/f041-v4-M-mobius-fix2-20261213.iJafW6:/workspace/f041-v4-M-descend-20261213.SuC4dy"
printf '%s\n' "$LEAN_PATH" > lean-path.txt
lean -DwarningAsError=true -o V4MaassNativeConsumer.olean -i V4MaassNativeConsumer.ilean V4MaassNativeConsumer.lean 2>&1 | tee native-consumer.strict.log
sha256sum V4MaassNativeConsumer.lean V4MaassNativeConsumer.olean V4MaassNativeConsumer.ilean native-consumer.strict.log
cat > V4MaassClassicalNativeFourier.lean <<'F041_SOURCE_EOF'
import V4MaassNativeConsumer

/-! F041.M.pde / M.section: consume the original classical representative
directly, with reduced-carrier L2 on that very representative. No independent
quotient L2 premise, normalized-frame PDE premise or replacement family. -/
namespace ImbalancedChen.Part3.M001
noncomputable section
open Set MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups
open ActualMaassFourierODE20261026a
open Gamma0QuotientCellPushforward20261025a
open Gamma0ActualConstantMode20261025a
open Gamma0CarrierAESection20261025a Gamma0CarrierMeasurableInverse20261025a
open Gamma0QuotientConullTransport20261025a
open NormalizedCuspHighTailMeasure20261026b
open MaassWeightedCoordinateL220261024zz
open NormalizedCuspCompactFourierFubini20261026b
open OriginalContinuousPoincarePackets20261110 ActualContinuousPoincarePairing20261110
open private maassOrderAt from ImbalancedChen.P3BM001ActualSquareE2W4B15OppositeMaassTrace

/-- The original reduced-carrier L2 condition and the native PDE on the same
Gamma0-invariant representative give the original Fourier rows of its descent. -/
theorem v4_actual_maass_fourier_rows_of_classical_native
    {ι : Type*} (z : ℕ) [NeZero z]
    (lambda : ι → ℝ) (φ : ι → ℍ → ℂ)
    (hφ : ∀ r (γ : CongruenceSubgroup.Gamma0 z) (w : ℍ),
      φ r (γ • w) = φ r w)
    (hL2 : ∀ r, MemLp (fun w : reducedCarrier z => φ r w) 2
      (reducedCarrierMeasure z))
    (hNative : ∀ r, ContDiffOn ℝ 2 (chartPullback (φ r)) upperDomain)
    (hNativePDE : ∀ r p, p ∈ upperDomain →
      -(p.2 : ℂ)^2 *
        (partialX (partialX (chartPullback (φ r))) p +
         partialY (partialY (chartPullback (φ r))) p) =
        (lambda r : ℂ) * chartPullback (φ r) p) :
    ∃ R : Bool → ι → ℤ → ℂ,
      ∀ r one m, m ≠ 0 → ∀ y : ℝ, 0 < y →
        frameFourier z (NeZero.pos z) (originalFrame one)
          (v4MaassDescend z (φ r) (hφ r)) m y =
          orderRadial m (maassOrderAt (lambda r)) y * R one r m := by
  let U : ι → Gamma0OrbitSpace z → ℂ :=
    fun r => v4MaassDescend z (φ r) (hφ r)
  have heq (r : ι) : U r ∘ orbitProjection z = φ r := by
    funext w
    exact v4MaassDescend_projection z (φ r) (hφ r) w
  have hU (r : ι) : MemLp (U r) 2 (carrierPushforward z) :=
    v4MaassDescend_memLp z (φ r) (hφ r) (hL2 r)
  exact v4_actual_maass_fourier_rows_of_native z lambda U hU
    (fun r => by rw [heq r]; exact hNative r)
    (fun r p hp => by rw [heq r]; exact hNativePDE r p hp)

#print axioms v4_actual_maass_fourier_rows_of_classical_native
end
end ImbalancedChen.Part3.M001
F041_SOURCE_EOF
lean -DwarningAsError=true -o V4MaassClassicalNativeFourier.olean -i V4MaassClassicalNativeFourier.ilean V4MaassClassicalNativeFourier.lean 2>&1 | tee classical-native-fourier.strict.log
sha256sum V4MaassClassicalNativeFourier.lean V4MaassClassicalNativeFourier.olean V4MaassClassicalNativeFourier.ilean classical-native-fourier.strict.log
echo 'STRICT CANDIDATES ONLY; kernel replay and actual-family signature binding still required'
