import Jacobson.UniversalVarianceIntegerMixedStates.Entry08
import Jacobson.UniversalVarianceIntegerTables.Grids08
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_08_00 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_00 entry08 = true := by decide +kernel
theorem active_08_02 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_02 entry08 = true := by decide +kernel
theorem active_08_04 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_04 entry08 = true := by decide +kernel
theorem active_08_06 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_06 entry08 = true := by decide +kernel
theorem active_08_08 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_08 entry08 = true := by decide +kernel
theorem active_08_10 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_10 entry08 = true := by decide +kernel
theorem active_08_12 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_12 entry08 = true := by decide +kernel
theorem active_08_14 : ActiveState.check 72 [8,67,70,71] NumericalData.group08 IntegerTables.window08_14 entry08 = true := by decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
