import ImbalancedChen.P2OriginalCompactQ80SmallRootsData
import ImbalancedChen.P2OriginalCompactQ80CertifiedReader
import ImbalancedChen.P2OriginalCompactQ80CertifiedWidth

/-! Candidate finite acceptance for thirteen complete original small roots.
Each group independently checks its frozen terminal upper payments.
The five root-7-left rows and existing right 128 rows are not repeated. -/
namespace ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining

open P2OriginalCompactQ80LeafUpperCertificate
open P2OriginalCompactQ80CertifiedReader
open P2OriginalCompactQ80CertifiedWidth
open P2OriginalCompactQ80EncloserSourceOnly

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Root00
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root00.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root00

namespace Root01
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root01.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root01

namespace Root02
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root02.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root02

namespace Root03
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root03.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root03

namespace Root05
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root05.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root05

namespace Root09
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root09.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root09

namespace Root13
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root13.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root13

namespace Root15
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root15.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root15

namespace Root16
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root16.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root16

namespace Root17
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root17.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root17

namespace Root18
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root18.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root18

namespace Root19
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root19.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root19

namespace Root20
abbrev rows := P2OriginalCompactQ80SmallRootsData.Root20.rows

theorem checked :
    upperBatchCheck (WithWidth.upper certifiedReader certifiedWidth) rows = true := by
  decide +kernel

theorem source_upper_le :
    ∀ row ∈ rows, (enclose row.1).upper ≤ row.2 :=
  checked_batch certifiedReader certifiedWidth certifiedReader_eq certifiedWidth_eq rows checked

end Root20

end ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining

#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root00.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root00.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root01.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root01.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root02.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root02.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root03.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root03.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root05.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root05.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root09.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root09.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root13.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root13.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root15.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root15.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root16.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root16.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root17.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root17.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root18.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root18.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root19.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root19.source_upper_le
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root20.checked
#print axioms ImbalancedChen.P2OriginalCompactQ80SmallRootsRemaining.Root20.source_upper_le
