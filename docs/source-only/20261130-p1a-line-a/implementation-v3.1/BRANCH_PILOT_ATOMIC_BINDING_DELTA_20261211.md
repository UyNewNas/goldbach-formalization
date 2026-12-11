# F031 V3.1 — actual branch pilot atomic binding delta

Design only. production_allowed=false. No recurrence replay, no new production table/row modules, no new analytic premises. This delta uses ACTUAL_BRANCH_PILOT_DEMAND_CENSUS_20261211.json (base 80a7235ddce0a5b9d47531fd42767eda007a41) and BRANCH_PILOT_ORIGINAL_ROWS_20261211.json (source 6c4f102a4c61d4d157bd4358c43aa306488be625). Canonical generic receipt source d96fb8d23aae030294fcad35cd785e7d75642698; 91 historical design declarations, not F031 acceptance.

## New read-only cross-audit
For DFS2601, 2838, 11297, original exact integer bounds, box charge, number of original zpieces, and both Q80 log pairs agree with the transitive demand census. DFS260 is represented separately by DFS260ConcreteProviderPilot, not in this three-row extract. Counts below are demand keys, not accepted declarations.

|DFS|original source slice (zero-based offset)|pieces|T keys|A keys|T tiles|A tiles|historical T tiles|charge Q80|
|---|---|---:|---:|---:|---:|---:|---:|---:|
|260|rows_443.take 1|8|47|24|23|23|0|919131887298703802|
|2601|(rows_2613.drop 113).take 1|6|45|23|18|18|6|12177341945304804273|
|2838|(rows_2928.drop 112).take 1|9|69|35|28|27|4|19997013761138256057|
|11297|(rows_11302.drop 246).take 1|2|11|6|4|4|3|9537838653399410418|

Names of non-260 source slices are derived from the pinned chunk IDs and must be checked by actual imports. Four pilots collectively demand 68 distinct T tiles, 67 A tiles, 11 historical T tiles. They all demand T.196608 and A.163840. DFS2601 A.24576 and DFS2838 A.30720 are interior tile-boundary keys; do not assign terminal A.163840 to nonexistent tile 1280. Canonical owner convention: for i>32768, b=(i-32769)/128, k=(i-32769)%128; for n<=163840, b=min(n/128,1279), k=n-128*b. Interior exact boundary can use right tile k=0; terminal uses b=1279,k=128. No default-value proof.

## Atomic execution recipe (same recipe indexed by each of the four actual DFS rows)
Every output is either a closed local equality/check, or a theorem with exactly the named upstream inputs. This is a design validation plan, not proof credit.

|ID|Inputs|One inference / executable proof action|Output|
|---|---|---|---|
|BP.01|original payload bounds, zpieces, charge, DFS260 constructor precedent|encode exact original fields as one literal singleton List (Bounds × RowPayload); preserve original order, rational numerator/denominator and witness tag|entries|
|BP.02|entries, imported original chunk and offset|sourceCheck entries ((rows_chunk.drop offset).take 1), bounded local kernel decision; require actual original Bounds constructor equality|source_checked|
|BP.03|BP.02, sourceCheck_sound|apply sourceCheck_sound toRect entries actualSlice|source_bound|
|BP.04|entries, original charge|kernel decision on sum of Row.upper of boundRows toRect entries|sum_checked|
|BP.05|original x/y log pairs and keys|kernel check logs.all (fun e => checkLog e.1 e.2); deduplicate equal keys only if exact values equal|logs_checked|
|BP.06|BP.05|apply logCatalog_sound|LogSound L|
|BP.07|canonical literal arrays, frozen sparse T demands|group by owner tile; for each group check exact size, local index and some value via tableReadGuarded; choose existing canonical dispatch equality|localT_checks|
|BP.08|BP.07, tile bound, tableKeys_guarded_bound|apply theorem per owner tile|bounded tileReader T facts|
|BP.09|BP.08, concatenated key lists|memFacts_append on fixed balanced tree; prove exact equality to original demand list, preserving order or use explicit membership transport|TBound|
|BP.10|canonical A arrays, frozen sparse A demands, actual prefix boundary proof|group by owner tile; prefixReadGuarded; require some exact value even for zero|localA_checks|
|BP.11|BP.10, prefix boundary, tile bound|prefixKeys_guarded_bound per owner tile|bounded prefixReader A facts|
|BP.12|BP.11, concatenated keys|memFacts_append then exact demand identity/membership transport|ABound|
|BP.13|CanonicalInputs T A from all concrete canonical suppliers|apply CanonicalInputs.readers; project both fields|hT,hA|
|BP.14|BP.09, BP.13.hT|apply tableCatalog_sound|TableSound t|
|BP.15|BP.12, BP.13.hA|apply prefixCatalog_sound|PrefixSound a|
|BP.16|BP.14, BP.15|directIntegral_sound t ht a ha|IntegralSound (directIntegral t a)|
|BP.17|entries, exact local L|kernel check rows.all (geometryCheck L)|geometry_checked|
|BP.18|entries, exact sparse t,a,L|kernel check rows.all (numericCheck (directIntegral t a) L)|numeric_checked|
|BP.19|BP.03/04/06/16/17/18|groupFromProviders on the same boundRows list, actual slice and charge|GroupFacts singleton actualSlice charge|

BP.01 is literal translation, not a proof; constructor tag conversion for the three new rows remains to be type-checked. BP.02/04/05/07/10/17/18 are finite checks; failure is a blocker, never a new hypothesis. BP.13 is NOT discharged by any pilot. For design validation, test BP.07–12 on exact existing local arrays and test BP.19 conditional only on the canonical reader agreements. Do not relabel that conditional result as unconditional GroupFacts. The global production proof must supply CanonicalInputs. Existing DFS260BatchedBinding already has the conditional groupFromBoundReaders; do not recreate it. Its tableReadCheck/prefixReadCheck currently use the same size/index/Option.some tests as GuardedReaderBinding; prefer the audited guarded entry points for new rows without changing already accepted declarations.

## Exact root elimination
RootAssembly's four consumer wrappers have strict/kernel receipts at e6eb1ee9c11a454447e49f69ce5048d63d826b70. Once actual fullGroup is available, finalReadable is exactly readableOfGroup xs11306 fullGroup (similarly compactOfGroup/exactOfGroup/finiteOfGroup). No global numericCheck, no alternative source list. Source drop18 transport and complete 11290-row coverage must be verified separately.

## Validation gates
1. Type-check actual singleton source slices and all original witness constructors.
2. Validate DFS260BatchedBinding and three additional conditional actual-row pilots, including negative, constant, zero-support branch coverage; distinguish branch zero from missing input. All local kernel checks must pass.
3. Validate Block443 24-batch source join plus multi-tile boundary and original first-drop18 path. Validate typed full source tree schedule/coverage without starting production.
4. Keep DESIGN_SPECIFIED_VALIDATION_BLOCKED until concrete canonical input construction recipe and full typed supplier DAG are audited and these representative validation gates pass. No new Lean acceptance asserted by this delta. No 16万-node recurrence generation.
