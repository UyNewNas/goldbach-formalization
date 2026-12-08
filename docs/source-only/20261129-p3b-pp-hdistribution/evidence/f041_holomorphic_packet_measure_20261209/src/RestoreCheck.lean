import HolomorphicMeasureApplicationCheck
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.M001.F041Drappeau20261203

open private holomorphic_cut_integral holomorphic_row_positive
  holomorphic_positive_packet holomorphic_negative_packet holomorphic_negative_integral
  from ImbalancedChen.Part3ActualHolomorphicPacketMeasure
open private checked_original_holomorphic_measure_packet
  from HolomorphicMeasureApplicationCheck

/-! Import check for the original H atomic integral under its literal cutoff,
the actual printed rows, the positive comparison and negative H zero branch.
Classical H data and raw ABL inputs remain explicit. The complete classical
H instance, trace binding, Maass part, final CR and S03/F041 remain open. -/
#check holomorphic_cut_integral
#check holomorphic_row_positive
#check holomorphic_positive_packet
#check holomorphic_negative_packet
#check holomorphic_negative_integral
#check holomorphic_packet_integral_le
#check checked_original_holomorphic_measure_packet

#print axioms holomorphic_cut_integral
#print axioms holomorphic_row_positive
#print axioms holomorphic_positive_packet
#print axioms holomorphic_negative_packet
#print axioms holomorphic_negative_integral
#print axioms holomorphic_packet_integral_le
#print axioms checked_original_holomorphic_measure_packet

end ImbalancedChen.Part3.M001.F041Drappeau20261203
