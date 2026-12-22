import ImbalancedChen.P5S1UnpairedEventualAssembly
import ImbalancedChen.P5S1ActualMarkedCutoff
import ImbalancedChen.S1ActualStartsWarm30
import ImbalancedChen.P5S1ActualLowerBuchstab
import ImbalancedChen.P5S1ActualUpperBuchstab
import ImbalancedChen.S1F043FiniteSignedPhysicalAssembly
import ImbalancedChen.S1LiteralThreeQuartersTerminal

/-!
# S1 hybrid acceptance entry point

The literal terminal is `ImbalancedChen.S1LiteralTerminal.eventually_realDb_threeQuarters_ge_oneThousandth`.
It retains the four exact finite-certificate inputs and the nine source-mathematical
estimates identified in the signed acceptance ledger. The supporting bridge modules
are imported for use and review; not all are direct dependencies of the terminal.
This file does not assert a standalone unconditional Lean theorem.
-/
