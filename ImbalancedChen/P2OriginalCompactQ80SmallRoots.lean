import ImbalancedChen.P2OriginalCompactQ80SmallRootsData
import ImbalancedChen.P2OriginalCompactQ80CertifiedReader
import ImbalancedChen.P2OriginalCompactQ80CertifiedWidth

/-! Candidate finite acceptance for root 7 left's five actual terminal rows.
The other 632 new rows are data only in this first bounded check. -/
namespace ImbalancedChen.P2OriginalCompactQ80SmallRoots
open P2OriginalCompactQ80LeafUpperCertificate
open P2OriginalCompactQ80CertifiedReader
open P2OriginalCompactQ80CertifiedWidth
open P2OriginalCompactQ80EncloserSourceOnly

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Root07Left
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root07Left.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root07Left
end ImbalancedChen.P2OriginalCompactQ80SmallRoots

#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRoots.Root07Left.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRoots.Root07Left.source_upper_le
