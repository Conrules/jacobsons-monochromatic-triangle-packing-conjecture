import Jacobson.UniversalVarianceIntegerMixedStates.Entry10
import Jacobson.UniversalVarianceIntegerTables.Grids10
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_10_00 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_00 entry10 = true := by decide +kernel
theorem active_10_02 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_02 entry10 = true := by decide +kernel
theorem active_10_04 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_04 entry10 = true := by decide +kernel
theorem active_10_06 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_06 entry10 = true := by decide +kernel
theorem active_10_08 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_08 entry10 = true := by decide +kernel
theorem active_10_10 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_10 entry10 = true := by decide +kernel
theorem active_10_12 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_12 entry10 = true := by decide +kernel
theorem active_10_14 : ActiveState.check 72 [10,90] NumericalData.group10 IntegerTables.window10_14 entry10 = true := by decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
