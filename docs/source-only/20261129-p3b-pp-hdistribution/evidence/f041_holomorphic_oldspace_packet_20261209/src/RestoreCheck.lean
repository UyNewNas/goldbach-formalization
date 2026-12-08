import HolomorphicOldspaceApplicationCheck
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.ActualHolomorphicPacket20261209

open private checked_original_holomorphic_oldspace_cut
  from HolomorphicOldspaceApplicationCheck

/-! Import check for the actual finite positive holomorphic oldspace comparison.
The unit norm, expansion and raw ABL inputs remain explicit; this check does
not assert the complete original S03 discrete packet or the F041 root. -/
#check printedCoeffMap
#check packetMap
#check holomorphic_oldspace_packet_le
#check checked_original_holomorphic_oldspace_cut

#print axioms holomorphic_oldspace_packet_le
#print axioms checked_original_holomorphic_oldspace_cut

end ImbalancedChen.Part3.ActualHolomorphicPacket20261209
