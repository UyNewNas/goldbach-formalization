# F031 V3.1 — local prefix tile and final consumer binding audit (2026-12-11)

Status: DESIGN_SPECIFIED_VALIDATION_BLOCKED. No production permission, no Lean edits or compilation. Supersedes neither the frozen mathematical target nor the existing V3.1 draft modules. This is a delta to DESIGN_DRAFT_RESUME_MANIFEST.json (2ff361a5bcfc07ff401a385464ba8cd5be58cdc4). Historical 44 generic accepted theorems are not concrete data acceptance. Compiler probes: Workspace HTTP 429; Slava Session terminated.

## Fixed inputs and scope
- Original rows: 11290, 91161 z pieces, Q80 sum 144428569432343675334761. Prefix18 stays accepted once. No new numerical table generation, no TableBatch0099, no per-index theorem production. Existing candidate data only, checked with generic exact kernel-verified checkers. Checking recurrence arithmetic still costs work: do not confuse batching with eliminating mathematical obligations.
- Historic cutoff 45440 = 32768+99*128. Use 99 actual historical tile objects (12672 values), not presumed historical equality from hashes.
- Generic accepted PAQIGeneric validation 150453dec30544d20d5c01f9c3b13b63255f3b51; draft HistoricalTileBinding 375c7a97e0218acae12ec9c59cec19b87dfee78a, PointPrefixProvider d7b2944860743b91b0f6466e625a7db0d663a99c, RootAssembly eced664838efc9367df2f7fb9f104322be12a6cc. Draft types/proofs not accepted.
- Every concrete check must produce kernel-checkable equality to original functions; Python is a producer, not a trusted premise. No new axiom, sorry, admit, native_decide or unsafe.

## New local prefix design delta
For b=0..1279 let s=128*b; let local table tile T_b have length 128; idx(b,k)=32769+s+k for k<128. Let prefix tile A_b have length 129 with endpoints a(s), a(s+128); adjacent prefix tiles overlap exactly at one endpoint. Canonical global prefix a is selected by quotient/remainder for n<163840 and final endpoint for n=163840.
The following finite array equalities are proof obligations, not claims that they already hold.

| ID (family) | all inputs | output | fixed derivation / stop boundary |
|---|---|---|---|
| L01[b] | exact T_b, b, historical reader r_b, accepted PrefixOK at 32768+128*(b+1), per-tile literal read equality | HistoricalTile tiles b, b<99 | historicalTile_of_reader; never use SHA as equality. Missing old source/object identity = BLOCKED |
| L02 | all L01[0..98], exact same tiles | hPast : forall b<99, HistoricalTile tiles b | finite index dispatch, then history_cut_agree. 99 not assumed |
| L03[b] | original already-generated candidate T_b, prior tail, lag tile, lag tail, b in [99,1280), equality of each input to canonical reader | TilePass tiles b | batch localCheck=true then localCheck_bind or bound_batch_pass; no new individual node theorem |
| L04 | L02, contiguous L03 ranges [99,1280), original remaining_tiles_agreement | hT : forall i<=196608, lookup tableArray i=tileReader tiles i | range_join then all_table_from_batches |
| P01[b] | b<1280, exact A_b, length 129, canonical a definition, boundary equalities A_b[128]=A_(b+1)[0] for b<1279 | forall k<=128, a(s+k)=A_b[k] | k<128 quotient/remainder; k=128 use next tile head or final endpoint; no global array unfolding |
| P02[b] | b<1280, k<128, s=128*b, T_b length 128, prevTail, reader_at/reader_initial | read at 32768+s+k equals previous tail if k=0 else T_b[k-1]; read at 32769+s+k equals T_b[k] | k=0 and k>0 separately; b=0 initial special case. Arithmetic only, no numerical estimates |
| P03 | actual advance definition and dependencies (must recover and inspect), P02, exact local reader | advance r (s+k) (A_b[k]) equals local advance on exact required read addresses | expand one original advance and apply local read congruence. If any extra address is used it must be explicitly included; until actual source checked this is OPEN_CONTRACT, not READY |
| P04[b] | A_b length 129, T_b, prevTail, original advance, P03, candidate local trace | PrefixRangePass r a s (s+128) | check all 128 equalities A_b[k+1]=localAdvance(k,A_b[k]); derive via P01 and P03. One batch per tile, not per-index theorems. Use Bool all and kernel decide on bounded local data |
| P05 | P04 ranges, a(0)=(0,0), hT | hA : forall n<=163840, fastPrimitive n=a n | prefixRange_join, prefixAgreement_from_ranges; test n=0,128,163840 |
| Q01[g] | hT, actual required table keys from local point group, exact key/value bindings | TableSound localCatalog | tableCatalog_sound. Missing key => none, reject; no default |
| Q02[g] | Q01, original q keys and I80 candidate pairs, all checkPoint true | PointSound localPointCatalog | pointCatalog_sound; cover q<=2, q>12, grid and non-grid |
| Q03[g] | hA, actual n/value keys | PrefixSound localPrefixCatalog | prefixCatalog_sound, no guessed address |
| Q04[g] | Q02/Q03, exact primitive query keys and candidate results | certified query catalog | original zero/partial/tail evaluation via QueryIntegralProvider; recover actual draft type and validate, do not claim complete before typed binding |
| Q05[g] | Q02/Q04, exact affine keys A,C,l,h, branch data | certified integral catalog | check original sorted, zero-width, constant and zero-support branches, preserve oriented rounding and exact rational key |
| R01[g] | exact original source chunk reference, row records, canonical toRect, prefix drop count (18 only on first chunk) | xs.map Row.rect=actual chunk rects | exact ordered map equality, including z0=z1=0; source identity proof not hash |
| R02[g] | exact same xs, checked logs, complete geometry chain and Q05, numeric checks | geometry and numeric facts | rowGroup_sound; verify rejection for omitted z piece or missing query |
| R03[g] | exact same xs and integer charges | group charge sum | closed bounded integer sum; no Python claim as proof |
| R04[g] | R01/R02/R03, original GroupFacts draft | GroupFacts xs rects charge | groupFromChecks or structure constructor |
| R05 | all original chunks in DFS order, actual original partition equalities, exact drop18, all R04 | GroupFacts rows ((fixedRows.drop 18).map toRect) originalRemainderUpper | groupAppend along original 61 chunks/60 joins; groupTransport with actual source and integer sum equality |
| F01 | R05 and original accepted consumers | compact, exact four cost, readable upper and finite endpoint roots | compactOfGroup/exactOfGroup/readableOfGroup/finiteOfGroup (or direct original calls); frozen root types unchanged |
| F02 | actual frozen root declaration and all F01, original imports | actual F031 terminal | compare exact type/value DAG to actual_positive_four_le_original; no root-name-only substitution. OPEN until original root identity rechecked |

## Validation-only gates before freezing / production
1. Recover source/object identities and toolchain, compile five existing draft modules as validation prototypes only; strict, independent kernel, axiom DAG. Reuse accepted object hashes.
2. Read actual advance and query definitions, close P03/Q04/Q05/F02 exact types and verify finite checks; canonical reader equality must be explicit at each edge. Confirm historical 99 blocks with real source/objects and generate no new candidate table.
3. Run smallest actual-data pilots: boundary b=0,98,99,1279, k=0,127,128, n=0,128,163840; point/query/integral branches including missing/wrong keys; two adjacent prefix tiles; one original source chunk (drop18); one full row with core and fringe. Record strict/kernel/identity, timings, peak RSS; negative test must reject.
4. Require per-ID mapping to exact propositions plus exhaustive coverage of actual dependencies. Until data manifest and these pilots pass, do not call design frozen or executable. No new Lean production node in this round.
5. Then and only then permit production batches, stop on mathematical/type mismatch, no silently expanded proof scope. Resource failure changes batch size only; if no workable bound exists, redesign local checker rather than return to per-node construction.

Open blockers: exact original advance read footprint, recovered historical identities and 99-tile generator execution, draft validation, actual data pilot, final original root identity/coverage. No numerical bounds or accepted integral counts changed.
