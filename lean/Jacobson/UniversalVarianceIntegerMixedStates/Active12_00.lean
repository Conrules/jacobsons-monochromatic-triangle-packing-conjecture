import Jacobson.UniversalVarianceIntegerMixedStates.Entry12
import Jacobson.UniversalVarianceIntegerTables.Grids12
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_12_00 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_00 entry12 = true := by decide +kernel
theorem active_12_02 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_02 entry12 = true := by decide +kernel
theorem active_12_04 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_04 entry12 = true := by decide +kernel
theorem active_12_06 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_06 entry12 = true := by decide +kernel
theorem active_12_08 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_08 entry12 = true := by decide +kernel
theorem active_12_10 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_10 entry12 = true := by decide +kernel
theorem active_12_12 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_12 entry12 = true := by decide +kernel
theorem active_12_14 : ActiveState.check 72 [12,105,106,107] NumericalData.group12 IntegerTables.window12_14 entry12 = true := by decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
