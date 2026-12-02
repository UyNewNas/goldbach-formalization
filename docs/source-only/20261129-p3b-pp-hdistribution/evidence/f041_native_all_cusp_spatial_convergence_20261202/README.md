# F041 native all-cusp initial spatial convergence

The original `cuspEisenstein_spatial_continuous` follows on Re(s)>1 for the literal width-normalized series and its original allowed rows. A compact upper-half-plane set lies in a bounded-height strip. The B59 real lattice-seed majorant remains summable after successive restriction to primitive and actual allowed rows. The complex summands are continuous at every spatial point, and their locally uniform sum is continuous.

T08 directly uses this theorem in `parabolic_constant_term` before the physical horocycle integration. The indexed old source was unavailable, so the proof was rebuilt with the accepted compact majorant and the original call signature.

The module passed warning-as-error compilation and independent `leanchecker` replay. Its audited theorem uses the project-allowed axioms. The dependency graph records separate type and proof-value edges for 29 project declarations in 7 modules.
