# V3.1 P/A/Q/I concrete design — exact transport and bounded checks
Status: DESIGN_FROZEN_FOR_GENERIC_VALIDATION, not production data acceptance.
Parent V3.1 design ff168dcfe45e46ee6492ae4ea3cbf48ba4b3d21c. TGeneric accepted object 0d06f5e85f8df321af719c8e6fdbf74c0d64ced50be72d1889f407488ac84148. V3 math unchanged. No TableBatch0099. All types below refer to original imports; no new integral/rounding definition.

## R.1 — exact key binding (shared by P/A/Q/I/L/N)
Input: K with DecidableEq, V, actual key k, entry : Option (K × V), provider f : K → V, proof ∀ k' v, entry = some (k',v) → f k'=v.
Define checkedRef k entry := match entry with none => none | some (k',v) => if k=k' then some v else none.
Output: checkedRef k entry=some v → f k=v.
Proof cases entry; none contradiction; some destructure; split on key equality; negative contradiction; positive substitute and inject Option.some. A missing index is none, not a default value. For array lookup use entry = arr[j]? and a checked per-block universal semantic result for the same array. All lookups include full key; I keys are (A,C,l,h), sorted keys (s,t,a), P keys q, W keys (a,b), A keys n, Q/L keys q. Multiplicity of roles retained. No hash alone proves semantic binding.

## P.1 — raw point locality
Inputs r,s : Nat → HistoricNode; a,b : Int; conditional evidence for tail r(196608)=s(196608); in middle branch r(queryIndex 16384 a b)=s(...), and if residual nonzero then equality at index+1.
Output pointWith r a b=pointWith s a b.
Proof split a≤2b; if true simp original pointWith; else split a>12b; tail rewrite single read; middle unfold original numerator, split residual=0; mesh rewrite first read, interpolation rewrite both; Boolean convex argument false. No arithmetic enclosure premise needed for exact equality.
P.2 Inputs TAgree : ∀ i≤196608, lookup tableArray i=r i; conditional bounds for above reads in middle branch, including index+1 only when residual≠0. Output pointWith (lookup tableArray) a b=pointWith r a b by P.1 applying TAgree. Bounds may be checked in concrete record; they must not be assumed without evidence. q.den positive supplied by Rat; exact q.num/den binding by original fastPoint. Output exact fastPoint equality.
P.3 Define local point candidate for each W record by original pointWith on a selector of at most two supplied HistoricNodes, keyed by actual queryIndex or tail index; branch and read-index equality proof via P.1. Check both I80 fields (do not require a nonexistent DecidableEq); I80 ext via cases. W and P record collections verified by List.all or Fin checks, not one theorem per W/P. For each local input supplied T value check index and connect to TReader via R.1; for small pilot permit explicit premise and label conditional. All original W branch checks still tracked. A small point record may contain redundant unused second value, but unused input cannot supply a required branch read.

## A.1 — exact primitive step and global induction
Input r : Reader, TAgree, n<163840, original primitive anchor fastPrimitive n=p.
Output fastPrimitive (n+1)=advance r n p via primitive_block_sound r n 1 and PrefixOK (32768+n+1) derived from TAgree, then rfl on runFrom one step.
A.2 Input candidate prefix reader a : Nat → Int × Int, a(0)=(0,0), ∀ n<163840, a(n+1)=advance r n (a n), TAgree.
Output ∀ n≤163840, fastPrimitive n=a n.
Proof Nat induction with bound generalized as implication. zero rfl on fastPrimitive 0, not full table; succ apply A.1 with IH and step equality. Existing historical anchors may reduce validation but internal prefix values still require equality. 
A.3 Define prefix tiles k=0..127 for n=128*b+k (include final endpoint n=163840 as last singleton). Local check all increments from n=128*b to n+127 against a tile of 129 consecutive values and table tile of 128 plus right boundary. Original advance reads only indices 32768+n and 32768+n+1 (reuse P.1 with exact endpoint/midpoint index arithmetic; or original CheckedRows.advance_congr proof pattern). Endpoints and shared prefix value must equal neighboring tile boundaries; no candidate copied under unrelated keys. Local prefix evaluation runs original advance on local table reader (initial node boundary handled). Output recurrence equality for every n; transport to A.2. Data from frozen F031_D04_PREFIX_VALUES and D04_TABLE_NODES, no new values. Already accepted anchors can be referenced, not recompiled. Use bounded List.all and independent batches.
## Q.1 — provider transport, all branches
Define partialWith point pref q :=
 let n:=cellIndex q; let a:=grid n; let p:=pref n;
 (p.1+lowerIncrement a q (point a).lo (point q).lo,
 p.2+upperIncrement a q (point ((a+q)/2)).hi).
Define tailWith pref last q :=
 let p:=pref 163840;
 (p.1+floor((q-12)*(last.ll/12: Int)), p.2+ceil((q-12)*ceilDiv last.hh 12)).
Define queryWith point pref last q := if q≤2 then (0,0) else if 12≤q then tailWith pref last q else partialWith point pref q.
Input branch-conditional equalities of actual fastPrimitive/candidate pref at used n, actual fastPoint/candidate point at a,q,mid, and last table value. Output query q=queryWith ... q by split h2,h12, unfold corresponding original definitions only, rw exact providers. This avoids global universal equality for all rationals. For concrete record use R.1 exact key binding for all needed roles and equality check on computed pair. Do not compare an arbitrary supplied a or n without deriving cellIndex/grid.
## I.1 — affine transport, five branches
Define sortedWith queryProvider s t a := if t≤2 then (0,0) else (max 0 floor((queryProvider t).1-(queryProvider s).2)/a, max 0 ceil((queryProvider t).2-(queryProvider s).1)/a), where division is inside floor/ceil and Int differences cast to ℚ exactly as original.
Define integralWith point queryProvider A C l h := if l=h then (0,0) else if A=0 then original constant formula with point C else if A<0 then sortedWith ... (A*h+C) (A*l+C) (-A) else sortedWith ... (A*l+C) (A*h+C) A.
I.1a sorted transport: inputs t>2 → query s/t equality, output original sortedIntegral equality; split t≤2, simp only, rw providers.
I.1b integral transport: inputs branch-conditional fastPoint C equality and query equality at A*l+C and A*h+C in nonconstant support; safe stronger conditional may require both even if support zero, but production must not invent extra certificate records. Use conditional hypotheses exactly: if l≠h,A≠0,A<0 and 2<A*l+C then two query equalities; positive branch uses 2<A*h+C. Split width/constant/sign, apply sorted transport. Output original integral equality.
I.2 record binds full parameter tuple and actual branch derived from original formula; checks output pair equality. Sorted/constant inputs via R.1; no reuse of numerically equal but differently keyed result. All five branches including zero support and zero width. Local decidable arithmetic validated by kernel.
## Design gates
R/P/A/Q/I generic lemmas first; source identities and #print axioms, strict warningAsError, independent leanchecker. No production row/prefix/table construction. Representative positive/negative tests: wrong key/missing reference, zero/mesh/interpolated/tail, last index, prefix start and boundary, partial/tail query, constant/positive/negative/zero support/zero width. Conditional sample proof not global production acceptance. T history adapter and multiblock test remain open. Per-ID coverage must be explicit; no final bound is treated as proof of unrelated exact intermediate data.
