# F043 — original upper consumer from full signed projection tail

Baseline 08aaf202d632f368b3c947f9205a6110b7d307d8. Source commit 7f27e90d6ff752ede9c542626cadbaa0cba107cc. S1 b=3/4; original F041/F043/S2 unchanged. Acceptance-only application, not unconditional closure.

New theorem ImbalancedChen.P3BWallPaidTerminal.checked_original_upper_from_full_projection_tail imports ImbalancedChen.P3BActualFullProjectionMode and the previously checked UpperConductorLogHalfApplicationCheck. Original consumer statement retained except the tail premise is replaced by the actual full signed physical projection with conductor 0 and physical cutoff max(D,R), D=floor(N^(191/384)), R=floor(sqrt(N)/log(N)^2097177). All original inputs hMajor,hDensity,hCap, ClassicalInputs, historical first tests, actual Row and Brun exclusions retained. Width is selected below min(widthMax,(κ/(4*(1+κ))-trim)/2) before applying the already accepted difference estimate at P=17. No change to order of δ,widthMax,width,CA,eventual even N,actual row. Norm triangle on B=-(A-B)+A yields CA+CB, where A is the full signed projection and B the prior log-half tail. The remaining tail is an explicit premise, not an axiom or a proved estimate.

## Evidence
Slava's Compile Env, Lean 4.33.0-rc1. Isolated /workspace/b-f043-full-upper-20261210-EzxGHk.
Prior mode source and object hashes matched 08aaf20 receipt.
LEAN_PATH: isolated upper directory, /workspace/b-f043-full-mode-20261210-En4JBS, /workspace/b-f043-loghalf-20261208-n7o15ka5/lib, /workspace/b-f043-low-projection-20261209-r1/lib and its parent-lean-path.txt.
Compile task ea8c69c8de6e4823bf09f540546edf53: lean -o UpperFullProjectionApplicationCheck.olean UpperFullProjectionApplicationCheck.lean, exit 0, elapsed 7.49 s, RSS 7749060 KiB.
#print axioms: [propext, Classical.choice, Quot.sound].
Independent checker task cd64888fea3b42d09be1fe0d29408db1: leanchecker UpperFullProjectionApplicationCheck, exit 0, elapsed 22.12 s, RSS 7075128 KiB.
Source SHA256 7f3eb2fdad64bf5eeb4cbf8db4ca0032d066a5ffcb1880e31fb3e747d4137ea9; object SHA256 cb0818d0a966ebde4999df29ffb49b326cdc6ca853ccd64dc63f0c61fad08fc4. GitHub readback exact, blob 9bbff257bba8981ca70911f48768056449a9cffd. Local object retained; no new Release archive or clean standard Lake/root rebuild.

## Exact remaining analytic cut
For every δ>0 and widthMax>0 choose 0<width<=widthMax and CA>=0 before eventual even N. For every actual Row K b trim width ζ with s.N=N outside wideBrunEligible OR oneBrunEligible, prove
norm(modeHighRemainderAbove 0 (max D R) s N N^(ω δ) N^(19/96) (tau δ) N^(ell δ) (keep δ N) (tag δ N)) <= CA*N/log(N)^17.
The existing support cap Q=floor(N^(3/5)) remains. No assumption of unsigned modulus averaging, no arbitrary independent coefficients, no additional row/rectangle restrictions. Existing full projection difference is already paid; do not reprove it, and do not introduce more defensive wrappers.

Next: attack the actual signed high-modulus estimate directly, using exact actual owner arithmetic/support and known manuscript-compatible distribution suppliers; if not provable, isolate a genuine analytic obstruction rather than create further wrapper declarations. F041 same-family applicability and matching density input remain separate unresolved obligations. 1 newly verified conditional consumer, 0 closed frozen F formulas; F041 and F043 OPEN. No A/C/G19 changes.
