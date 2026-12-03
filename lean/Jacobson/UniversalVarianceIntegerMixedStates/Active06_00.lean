import Jacobson.UniversalVarianceIntegerMixedStates.Entry06
import Jacobson.UniversalVarianceIntegerTables.Grids06
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_06_00 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_00 entry06 = true := by decide +kernel
theorem active_06_02 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_02 entry06 = true := by decide +kernel
theorem active_06_04 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_04 entry06 = true := by decide +kernel
theorem active_06_06 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_06 entry06 = true := by decide +kernel
theorem active_06_08 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_08 entry06 = true := by decide +kernel
theorem active_06_10 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_10 entry06 = true := by decide +kernel
theorem active_06_12 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_12 entry06 = true := by decide +kernel
theorem active_06_14 : ActiveState.check 72 [6,56] NumericalData.group06 IntegerTables.window06_14 entry06 = true := by decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
