import Jacobson.UniversalVarianceIntegerMixedStates.Entry13
import Jacobson.UniversalVarianceIntegerTables.Grids13
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_13_00 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_00 entry13 = true := by decide +kernel
theorem active_13_02 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_02 entry13 = true := by decide +kernel
theorem active_13_04 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_04 entry13 = true := by decide +kernel
theorem active_13_06 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_06 entry13 = true := by decide +kernel
theorem active_13_08 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_08 entry13 = true := by decide +kernel
theorem active_13_10 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_10 entry13 = true := by decide +kernel
theorem active_13_12 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_12 entry13 = true := by decide +kernel
theorem active_13_14 : ActiveState.check 72 [13] NumericalData.group13 IntegerTables.window13_14 entry13 = true := by decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
