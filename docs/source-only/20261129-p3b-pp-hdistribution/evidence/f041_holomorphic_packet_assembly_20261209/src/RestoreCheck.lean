import HolomorphicAssemblyApplicationCheck
import Batteries.Tactic.OpenPrivate

namespace ImbalancedChen.Part3.ActualHolomorphicPacket20261209

open private forms_linearMap_basis_energy_eq oldspace_divisor_loss
  from ImbalancedChen.Part3ActualHolomorphicPacketAssembly
open private checked_original_holomorphic_formsBasis_cut
  from HolomorphicAssemblyApplicationCheck

/-! Import check for the original fixed-weight positive holomorphic packet on
the complete existing formsBasis. Geometric decomposition, unit norms,
expansion and raw ABL inputs remain explicit. The complete H measure,
original S03 discrete packet and F041 root remain outside this check. -/
#check forms_linearMap_basis_energy_eq
#check formsBasis_packet_eq_sum_oldspaces
#check oldspace_divisor_loss
#check holomorphic_formsBasis_packet_le
#check checked_original_holomorphic_formsBasis_cut

#print axioms forms_linearMap_basis_energy_eq
#print axioms formsBasis_packet_eq_sum_oldspaces
#print axioms oldspace_divisor_loss
#print axioms holomorphic_formsBasis_packet_le
#print axioms checked_original_holomorphic_formsBasis_cut

end ImbalancedChen.Part3.ActualHolomorphicPacket20261209
