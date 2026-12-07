import MathlibNt.Wu2008DoubleSieve.FiniteWeights
import MathlibNt.Wu2008DoubleSieve.Buchstab
import MathlibNt.Wu2008DoubleSieve.ConvolutionBV
import MathlibNt.Wu2008DoubleSieve.NonunitRoughUniformCore

/-! Source-only research overlay. These files live in research/wu2008/src
at the pinned upstream revision, not in its root Lake library. Do not
import into production until their exact source, build and proof terms
are independently audited. The manuscript's weighted transitions,
complete-level bounds and unit handling still require application proofs. -/
namespace ImbalancedChen.MainlineC.ResearchReuse
export Wu2008DoubleSieve
  (finite_three_prime_upper_weight finite_buchstab convolution_bombieri_vinogradov)
end ImbalancedChen.MainlineC.ResearchReuse
