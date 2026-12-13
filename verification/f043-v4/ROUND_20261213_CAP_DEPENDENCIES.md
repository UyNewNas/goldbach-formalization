# F043 V4 cap dependencies — round 12

V4 nodes rechecked from blueprint-1106-20261213-v4.zip: F043.9.rev1 depends on F043.8 and F043.1.rev1; original-slot cap only; choose log-width exponent before Mellin height; identical physical rho for count and mean; exclude exact product N from distance moments.

Paired task 4bf850df2dc94be6b91228e591a0cc7b exit 0, with both per-module exit codes 0.
- CapCount (3 declarations): source SHA256 cc0a73c709be0777368afb2458c4ff28a6da9541ca5dcde2bbc25d5c669f23bd; object d562919a21472170f90e208cc210b2f05a15f89b7f924234af821bd3f297174e; promoted commit 6c63e465430b023b2913328c98c6001f127ba352.
- CapOrdinaryMoment (4 declarations): source 0612df11cd2ce3e7c053bc78975fbddc1395f13193da2fcb2a226074956f7655; object 9946c917bb26d45a85160b68bffedd2f2999792dc83992a90168714379080a01; promoted commit 1eb9f03e1f169a31460b7a97c4458c4a28caaced.
Standard axiom audit passed for all seven. Two nonfatal lint warnings in ordinary moment.

Terminal task cab3516e4bed4d1f9f58fef09aff2b7d: all five source bytes and object hashes checked, but exit 1 before declaration elaboration, because the selected isolated module root lacked ImbalancedChen/Part3DistributionTargets.olean. No mathematical failure inferred. Re-run task b521f098f89544bdab4ad541a1bc588d queued; fills only missing historical dependency links in the isolated directory, preserves the five verified new objects, and retries terminal build. No production mutation.

Geometry binding still open: the terminal count K must be supplied on actual effective original tuples, not the full unweighted capBand. For absolute half-width delta = Delta R with 0 <= Delta <= 1/2, an occupied chart provides R <= 2(U_i+1). Thus band integer cardinality <= 2 Delta R + 1 <= 4 Delta(U_i+1)+1. This supplies capBox_card_le_relative only after proving the interval-card bound and actual chart cover. Empty charts contribute zero. For fixed k, coefficient divisor order J, amplitude order m and moment order H, choose B > 2A+2m+H+k (or strictly larger to allow any fixed extra log loss), Delta=(log N)^(-B), then Mellin height. The exact-product term uses N divisor multiplicity and physical support theta_*<1; do not evaluate divisor moments at zero. k=0 is separate under F043.1.rev1. Smooth real cutoff and derivative family must still be bound at actual caller, not inferred from a finite function. No new theorem or external hypothesis is asserted by this note.

Cumulative isolated build 39/41 declarations. No independent full kernel replay, clean dependency rebuild, or complete F-node acceptance.
