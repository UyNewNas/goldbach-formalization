# F031 V3.1 — direct historical full-table reuse design

Source inventory b9995899e4ee52c7d4d5094177928641a6d92f63. All 67 grouped source blobs match archived normal/kernel PASS receipts; 640 blocks cover 163840 nonconstant nodes. Actual restored olean bytes/import identity not yet checked. DESIGN_SPECIFIED_VALIDATION_BLOCKED, no production permission.

## Replace H01–H04 priority, not frozen mathematics

Old 256-node blocks are already proofs of the exact same table; not merely numeric candidates. Do not restart TableBatch0099 or rerun the 1181 proposed 128-node recurrence checks if old objects can be restored.

Exact original statements (blobs 25fbee0036ed43917538cfb1324e860949c28251, 33d09026ee87cec1f0a79f0100fdaea8e014d5d4, 2b149a21f75f497f4ba8be98e588c9bb3d4a2a8a):
- Node is an abbrev of HistoricNode.
- tableArray_lookup : lookup tableArray = table 16384 12.
- sourceTable_eq_historical : sourceTable = table 16384 12.
- rows_sourceTable_at (s : Nat) (vs : List Node) (h : Rows s vs) (j : Nat) (v : Node) (hi : s+j <= 196608) (hv : vs[j]? = some v) : sourceTable (s+j) = v.
- completedNode_initial and sourceTable_of_completed give the constant prefix.

H-R1 (restore): use inventory exact source blob, receipt source/olean hashes, strict/kernel log identities for 67 modules. Check actual restored objects, toolchain, transitive import identities; do not recompile identical objects just because they are old. If unavailable, stop and mark recovery blocked before choosing a fallback.

H-R2 (canonical reader): define B(t) to be the original bNNNN literal list, t<640. Each original bNNNN_sound has Rows (32769+256*t) B(t). Prove length 256 with one generic induction on unpackRows (list length; no integer value evaluation), verify exact declaration types at the pinned source. Dispatch to the original list and original proof together, in 67 bounded module groups; join ordered ranges. No copied numeric table, no 163840 equality theorems. If any bNNNN does not use unpackRows 256, recover its actual length proof instead.

H-R3 (generic point binding): for 32769<=i<=196608, t=(i-32769)/256, j=(i-32769)%256. omega proves t<640, j<256, i=32769+256*t+j. The local list length and getElem?_eq_some_iff (verify exact library lemma) yield hv : B(t)[j]? = some v for the selected v. Apply rows_sourceTable_at to the exact B(t) and its Rows proof. Convert using congrFun tableArray_lookup i, congrFun sourceTable_eq_historical i, and equality transitivity. For i<=32768 use completedNode_initial and sourceTable_of_completed; check initialNode=initial definitionally. Result hOld : forall i<=196608, lookup tableArray i=oldReader i. Avoid reducing the global sourceState/tableArray.

H-R4 (V3.1 local adapter): if retaining tileReader, define T_b as the slice of B(b/2) at offset 128*(b%2) of length 128 (no new candidate integers). For k<128 prove lookup(T_b) k=the selected B(b/2)[128*(b%2)+k] from slice/index facts; arithmetic proves global index equivalence. Or adapt P02/Q01 to oldReader directly with the same hOld. Prefer direct reader if it avoids additional array copying, and use the tile version only if validation shows it is simpler. Must choose after prototype pilot, not silently treat alternatives as accepted. In either case no new recurrence checking is logically necessary once old objects and hOld are bound.

H-R5: validation pilots at indices 32768,32769,33024,33025,45440,45441,196608. Require strict+independent kernel, exact import DAG, allowed axioms only. Test omitted/wrong block identity rejected by proof binding; numeric evaluation of entire global recurrence prohibited. No new numerical acceptance claimed.

## Row partition: resolved actual design inputs

Original fixedRows is rows_11306, exact length 11308. First original chunk rows_229 length 231, so drop18 leaves 213; second rows_257 length 29; third rows_443 covers DFS [260,447), 187. Last rows_11304 covers [11305,11308), 3. Full 61-chunk and 60-join ordered manifest in companion JSON. Each R01 uses actual source declaration and original toRect (all six fields), not arbitrary chunk ordering. Remaining 11290 rows and 91161 z pieces (79307 core,11854 fringe); exact sum 144428569432343675334761. Python export receipt is geometry/replay evidence, not Lean proof. Raw gzip payload still must be restored and independently decoded and checked. Prefix18 is retained once.

## Freeze status

V01 now has actual source + archived receipt inventory; it is not fully passed because restored olean bytes, payload decoding, and existing primitive-prefix trace inventory remain missing. V02–V05 remain open. Only proof design changes this round. No new Lean production theorem, no new accepted numeric row, no change of F031 target, no F037 scope. The historical full-table receipt is distinct from the V3.1 cutoff 45440: do not treat the latter as the frontier of all historical arithmetic proofs.
