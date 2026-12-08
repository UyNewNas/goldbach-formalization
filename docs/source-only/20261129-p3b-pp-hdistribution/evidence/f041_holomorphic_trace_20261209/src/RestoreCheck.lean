import ImbalancedChen.Part3ActualHolomorphicTrace
import HolomorphicTraceApplicationCheck
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203

open private holomorphic_trace_scale_sq holomorphic_trace_row_scaled
  from ImbalancedChen.Part3ActualHolomorphicTrace
open private checked_original_holomorphic_trace
  from HolomorphicTraceApplicationCheck

/-! Restore the same actual canonical H row, original two-cusp atom scale,
both original sign branches and original full-label holSpectrum sum.
Maass summability, continuous integrability and the native full geometric
trace identity remain explicit. Full classical H/S03/F041 remain open. -/
#check holomorphic_trace_scale_sq
#check holomorphic_trace_row_scaled
#check holomorphic_trace_atom_positive
#check holomorphic_trace_atom_negative
#check holomorphic_trace_sum
#check checked_original_holomorphic_trace

#print axioms holomorphic_trace_scale_sq
#print axioms holomorphic_trace_row_scaled
#print axioms holomorphic_trace_atom_positive
#print axioms holomorphic_trace_atom_negative
#print axioms holomorphic_trace_sum
#print axioms checked_original_holomorphic_trace

end ImbalancedChen.Part3.M001.F041Drappeau20261203
