# F031 V3.1 LGNS concrete implementation design
Status: DESIGN_SPECIFIED_GENERIC_VALIDATION_REQUIRED
Parent V3.1 ff168dcfe45e46ee6492ae4ea3cbf48ba4b3d21c; T design 44b72218398f106489e108ffa03b466b3e354c1f; PAQI design bcd8b84503235c3394cfa7cacbd2be0b7c4dfc0f, generic object c52ccd2ddf4a0f104cd56adff3c3d7f167f928668dc73691f21eb7e9a85cb014. V3 original graph and roots unchanged. No production data accepted here.

## C.0 Shared interface, exact key binding and rejection
Let I : ℚ → ℚ → ℚ → ℚ → Option (ℤ × ℤ) and L : ℚ → Option I80, with
ISound := ∀ A C l h v, I A C l h=some v → integral A C l h=v
LSound := ∀ q v, L q=some v → logI q=v.
These are actual Lean propositions to be supplied by certified bounded batches and checkedRef_sound, never assumed at the final roots. A missing/wrong key yields none. Every optional computation uses do bind; any missing required entry means none/false; unneeded branch does not read records. For proving composite soundness, use this exact procedure once per function: case split actual branch; cases on each Option subcall; none branch contradicts success; some branch apply child soundness with the exact key, rewrite original definition one layer, reduce branch, use constructor injection on final some equality. No proof of a value on a failing branch. A helper theorem bind_success: (do let x←u; f x)=some y → ∃ x,u=some x ∧ f x=some y follows by cases u, simp; reuse instead of rediscovering bind cases. Option wrappers are new executable definitions only, not substitutes for original mathematical definitions.

## L.1 Original log interpreter
Input each frozen V3_LOG_QUERIES record (key q, candidate I80), its V3_LOG_POINTS and LOG_ODD_STEPS if needed. Define checkLog q v := decide ((logI q).lo=v.lo) && decide ((logI q).hi=v.hi). Soundness: unfold Bool.and, of_decide_eq_true, i80_fields_eq. No Real.log is evaluated. Direct logI contains a bounded 32-term integer interpreter, so test one record and a bounded collection first; if resource failure use exact original oddStep/state recurrence with same signed rounding, not another approximation. For auxiliary oddLoop states, local check oddStep and induct over the literal 32-step list, attach exact initial state and final atanhBounds equations; then actual reduction/scale/endpoint assembly from V3 rule LOG_LOOP_CONS etc. If direct log check bypasses trace, intermediate ID statuses stay not-proved until separate exact state trace acceptance; no automatic mark green. For each record block List.all checkLog=true gives per-index semantic theorem by List.all_eq_true + finite get/member lemma; L provider reads by full key via checkedRef_sound. Use original positive q constraints at consumers (logGuard checks actual logWidth).
## G.1 Chain geometry
Inputs R, l, h, ps exactly original Rect and ZPiece list. Define chainCheck R l h [] := decide(l=h); chainCheck R l h (p::ps) :=
 decide(l<p.stop) && decide(p.stop≤h) && decide(p.stop≤zcore R ∨ zcore R≤l) &&
 check (withZ R l p.stop) p.plane p.witness &&
 decide (diag R=true → p.witness=.above → p.plane.b=p.plane.c) &&
 chainCheck R p.stop h ps.
Output chainCheck=true → chain R l h ps. Proof induction ps generalizing l; nil of_decide_eq_true; cons split and extract six clauses, use IH on last and exact original chain constructor. Original cap check already checks p.b,p.c,upper,sourceGate; no need to replace or omit tent/base/above conditions.
## G.2 Leaf geometry
Inputs L and LSound, original R and row.pieces. geometryCheck retrieves x=L(R.x1/R.x0), y=L(R.y1/R.y0); none returns false. Check original six non-log guard clauses as conjunction: 0<x0, x0<x1,0<y0,y0<y1,x1≤19/96,(diag R=true ∨ y1≤x0); check 0<x.lo and x.lo≤x.hi and same y; check if 1/100<zmax R then chainCheck R (1/100) (zmax R) ps else true. Output geometryCheck=true → GeometryOK row. Proof success extract actual L keys via LSound, rewrite logGuard/logWidth, construct original leafGuard, implication intro uses branch of zmax check and G.1. All clauses checked, including empty support and diag/above. On missing log, reject even if support empty because leafGuard requires log guards.
## N.1 Local exact charge evaluators
All definitions below return Option; all non-provider arithmetic is original exact rational/integer operators. Use actual source A0,A1,B0,C0,D0,left,right,weight,newMean,newMax,chosen,core,diag. I calls use exactly listed keys, no parameter substitution by hash. Proof for each row of this list is C.0's bind/branch proof with original named def unfolded exactly once.

N.1a oldPieceO R p exh eyh l h:
 v←I (A0 R p) (C0 p) l h;
 if 2≤A0 R p*((l+h)/2)+C0 p ∧ A0 R p<A1 R p then
   w←I (A1 R p) (C0 p) l h;
   some floor((1-weight R p exh eyh)*v.1 + weight R p exh eyh*w.1)
 else some v.1.
 Output some u → P2OriginalCompactPrimitive2DCore.oldPiece ...=u.
N.1b oldChargeO R p exh eyh:
 let l=left R,h=right R,a=A0 R p,c=C0 p;
 if a=0 then oldPieceO ... l h else let k=(2-c)/a;
 if l<k∧k<h then u←oldPieceO ... l k; v←oldPieceO ... k h; some(u+v) else oldPieceO ... l h.
 Output exact oldCharge equality using N.1a twice for split branch.
N.1c coreChargeO R p exl exh eyl eyh:
 v←I (newMean exl eyl) (-1) (left R) (right R);
 u←oldChargeO R p exh eyh;
 some(max 0 (v.2-u)).
 Output original coreCharge equality.
N.1d actualCoreChargeO R p:
 x←L (R.x1/R.x0); y←L (R.y1/R.y0);
 exl=(R.x1-R.x0)*Q/x.hi, exh=(R.x1-R.x0)*Q/x.lo, eyl=(R.y1-R.y0)*Q/y.hi, eyh=(R.y1-R.y0)*Q/y.lo (all casts ℚ).
 use coreChargeO; output original actualCoreCharge equality using original momentLo/momentHi/logWidth and LSound.
N.1e rawChargeO R p:
 v←I (newMax R) (-1) (left R) (right R);
 u←I (A0 R p) (C0 p) (left R) (right R);
 some(max 0 (v.2-u.1)).
 Output original rawCharge equality.
N.1f pairedPieceO l h A C B D:
 ac=chosen A C l h;
 v←I (ac.1+B) (ac.2+D) l h;
 u←I ac.1 ac.2 l h; some(max 0 (v.2-u.1)).
 Output original Paired.piece equality.
N.1g pairedUpperO l h A C B D:
 if A=0 then pairedPieceO l h A C B D else k=(2-C)/A;
 if l<k∧k<h then u←pairedPieceO l k A C B D; v←pairedPieceO k h A C B D; some(u+v) else pairedPieceO l h A C B D.
 Output original pairedUpper equality.
N.1h fringeChargeO R p:
 u←rawChargeO R p; v←pairedUpperO (left R) (right R) (A0 R p) (C0 p) (B0 R p) (D0 p); some(min u v).
 Output original fringeCharge equality.
N.1i pieceChargeO R p isCore:
 if isCore then actualCoreChargeO R p else fringeChargeO R p.
 Output original pieceCharge equality.
N.1j innerTotalO R l [] := some 0;
 innerTotalO R l (p::ps) := do u←pieceChargeO (withZ R l p.stop) p.plane (core R p.stop); v←innerTotalO R p.stop ps; some(u+v).
 Output original innerTotal equality, by list induction generalizing l, extract both successes, IH at p.stop.
N.1k roundedBoxChargeO R diag total:
 x←L (R.x1/R.x0); y←L (R.y1/R.y0);
 some (Certificates.P2HistoricLogPointInterpreter.ceilDiv
 (total*x.hi*y.hi*(if diag then 2 else 4)) ((2:ℤ)^80*(2:ℤ)^80)).
 Output original roundedBoxCharge equality, rewrite logWidth and LSound.
N.1l boxChargeO R ps:
 if zmax R≤1/100 then some 0 else
 u←innerTotalO R (1/100) ps; roundedBoxChargeO R (diag R) u.
 Output original boxCharge equality.
N.2 numericCheck row := match boxChargeO row.rect row.pieces with none=>false | some v=>decide(v≤row.upper).
 Output numericCheck=true → NumericOK row using N.1l and of_decide_eq_true. Same row as G.2 and S. Never change upper or charge.
N.3 For explicit V3 intermediate IDs: every N evaluator successful equality identifies actual named original call, but output matching the literal candidate must also be checked against that record. If fused evaluator doesn't expose a candidate intermediate, do not mark that ID accepted. Store trace-to-ID and exact key + value association, including local guards and split flags. Source-driven DAG proof may bypass redundant intermediate materialization; proof coverage and final root closure must be reported separately.

## S.1–S.4 fixed source and assembly
S.1a For each source chunk c, construct Lean list boundsC from original typed source literal records, certC from Row(toRect bound,pieces,upper) in fixed order; prove certC.map Row.rect=boundsC.map toRect by List.map and exact per-record shape. Ensure certC is one actual definition reused by all G/N/S proofs. S.1b compare boundsC with exact original source term rows_ref (first ref229 drop18) by bounded list equality in kernel; use original Bounds decidability, no hash as equality. S.1c transport with congrArg (List.map toRect), join through 60 original append nodes (first drop18 on left twice); no whole-tree reduction.
S.2a define generic allGeometryCheck and allNumericCheck (List.all over same certC); soundness via List.all_eq_true and G.2/N.2 for members, providers sound on every actual successful lookup. S.2b exact chunk sum using List.map Row.upper / sum and kernel integer equality.
S.3 join two cert lists with List.append. Input child source maps, both forall predicates, child sums and exact parent sum; output joined source map via List.map_append, forall via List.mem_append, sum via List.map_append/List.sum_append and exact integer addition. Repeat source tree with bounded modules. S.4 root cert_11306 binds to fixedRows.drop 18, verifies 11290 rows, exact sum 144428569432343675334761. Apply original four consumers exactly, no other F.
## Acceptance pilots and coverage
Test L positive and wrong log, G actual cap witnesses/diag/core/fringe/empty and malformed geometry, N missing/wrong key, both branches for every optional layer (split/unsplit, core/fringe, empty support), S ref229 drop18 and wrong order/sum. Use existing freeze data, no production table or whole-row run until D1/D2 checks. Generic proofs conditional on provider semantic soundness; no assumptions survive roots. All successful checks and rejection tests strict + independent kernel + allowed axiom audit. No native_decide/sorry/admit/unsafe/new axiom. Per-ID coverage audit remains mandatory; no declaration accepted merely by having a design.
