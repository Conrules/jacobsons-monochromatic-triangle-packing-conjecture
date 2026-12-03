import Jacobson.UniversalVarianceIntegerMixedStates.Entry09
import Jacobson.UniversalVarianceIntegerTables.Grids09
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_09_00 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_00 entry09 = true := by decide +kernel
theorem active_09_02 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_02 entry09 = true := by decide +kernel
theorem active_09_04 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_04 entry09 = true := by decide +kernel
theorem active_09_06 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_06 entry09 = true := by decide +kernel
theorem active_09_08 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_08 entry09 = true := by decide +kernel
theorem active_09_10 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_10 entry09 = true := by decide +kernel
theorem active_09_12 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_12 entry09 = true := by decide +kernel
theorem active_09_14 : ActiveState.check 72 [9,74,75,79,80] NumericalData.group09 IntegerTables.window09_14 entry09 = true := by decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
