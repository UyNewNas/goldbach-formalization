import ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128Data
import ImbalancedChen.P2OriginalCompactQ80CertifiedReader
import ImbalancedChen.P2OriginalCompactQ80CertifiedWidth

/-! Uncompiled bounded F031 candidate. Run ordinary Lean, independent
leanchecker, and the two axiom reports before accepting this finite batch. -/
namespace ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128

open P2OriginalCompactQ80LeafUpperCertificate
open P2OriginalCompactQ80CertifiedReader
open P2OriginalCompactQ80CertifiedWidth
open P2OriginalCompactQ80EncloserSourceOnly

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

abbrev rows := P2OriginalCompactQ80LeafUpperBenchmark0128Data.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128

#print axioms ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80LeafUpperBenchmark0128.source_upper_le
