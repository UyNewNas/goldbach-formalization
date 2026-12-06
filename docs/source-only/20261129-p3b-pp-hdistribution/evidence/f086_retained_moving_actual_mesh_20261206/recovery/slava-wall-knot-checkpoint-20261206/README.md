# W627: wall/knot-payment recovery checkpoint

Baseline: 931c53b6a1d6f0b68a5cc2d78cb1d8d817a8bb85. Phase I b=3/4. Unchanged F043/F086 same-witness W grouping bridge. Scope: verification and recovery of existing original dependencies, not new mathematical claims.

The prior blocking namespace lookup was solved by constructing a separate B object root with the original G19 and B ImbalancedChen objects (1708 linked files, no differing primary objects or interface metadata collisions). The MathlibNt namespace was then extended with the pinned package objects: all 444 overlapping primary .olean files were byte-identical. No existing G19 or other mainline object was overwritten. Source/object selection and actual imports are recorded in the receipts; the full overlay recipe and all logs are retained in the worker archive.

ActualPrimePolyhedralTestFunctions: the previously built, byte-identical object now passed complete type/axiom audit (17.164 s) and separate leanchecker replay (4.027 s). AffinePrimeWallReserve: unchanged locked source, strict compile 3.431 s, audit 2.333 s, replay 3.742 s, all exit 0.

The actual source consumer of the wall reserve is P5ZU1011OriginalSixteenKnotPayment.exists_uniform_masked_strip_reserve. The required 36-object import cut for this existing consumer was entirely recovered. The checkpoint also carries the wall supplier and prior polyhedral baseline object: 38 modules total. Of these, 24 match the original recorded object bytes; 10 historical objects were recompiled from exact source, have differing object hashes, and passed separate axiom and kernel checks; 4 are nodes of the original W627 continuation cut. The differing objects are not represented as byte-identical. No new table data or theorem statements were created.

## Exact consumer acceptance

The sole tracked source modification is six proof-script-only linter/deprecation fixes in P5ZU1011OriginalSixteenKnotPayment.lean: three unnecessary simpa-to-simp changes, two deprecated names replaced by their current names, one unused simp argument removed. Definitions, theorem heads, policies, walls, masks, actual weights, table source, constants and quantifier order are unchanged. Historical imports retain their project default warning mode where necessary; the final consumer is compiled with warningAsError=true.

Final consumer: strict 6.179 s; complete root-type and module-owned axiom audit 4.576 s (59 owned declarations); separate leanchecker 4.475 s. All exit 0. Both existing roots exists_uniform_masked_strip_reserve and exists_uniform_masked_replacement_reserve were printed and checked, with only propext, Classical.choice, Quot.sound. These are the original knot-wall replacement payment, with width and common threshold chosen before all keep masks and narrower strips. They do not prove the remaining retained moving signed AP error or close F086.

## Archive and boundaries

Archive: /workspace/line-b-w627-20261206/b-w627-wall-knot-recovery-20261206.zip
Bytes: 11321901
SHA-256: a578c3f08380b0d5b0d85093e43b56fbce50c2b913d7b116e14ac4d4150d8665
Manifest SHA-256: 58270cf0b05beedd12e56dd4c822fd1b844e15419648b61e35b29c26ae6d8033
217 member hashes checked; 38 new/recovered objects extracted; isolated restore import of both root declarations exited 0 in 4.436 s. Incremental archive needs existing pinned/shared base objects; not a standalone clean-machine installation. No Release upload interface is available here; the GitHub Release archival requirement is not fulfilled. The actual objects and full logs remain in the persistent isolated worker.

Four W627 nodes revalidated this round: AffinePrimeWallReserve, P5ZU1011OriginalSixteenWalls, P5ZU1011OriginalSixteenResidualWalls, P5ZU1011OriginalSixteenKnotPayment. Prior 6 plus 4 = 10/627 recorded recovery nodes. This is not a measure of mathematics completion, nor a whole-worker missing-object count. All 36 nodes of this local import cut are restored, but the original W same-witness bridge remains SOURCE_ONLY_UNCOMPILED. F043/F086/hUpper/S1 terminal and numeric closures added: 0. Full87 non-Brun complement and Phase II untouched. Earlier platform-blocked transfer of the three rough-slot overlay files was not retried or bypassed. The next required continuation is the original snapped-table and actual W grouping supply chain, or the original rough-HB dyadic chain once the permitted sources are available; no new mathematical family.
