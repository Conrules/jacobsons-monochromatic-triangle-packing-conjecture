import Jacobson.StationarityIntegerMixedStates.Entry04
import Jacobson.StationarityIntegerTables.Grids04
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_04_00 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_00 entry04 = true := by decide +kernel
theorem active_04_02 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_02 entry04 = true := by decide +kernel
theorem active_04_04 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_04 entry04 = true := by decide +kernel
theorem active_04_06 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_06 entry04 = true := by decide +kernel
theorem active_04_08 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_08 entry04 = true := by decide +kernel
theorem active_04_10 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_10 entry04 = true := by decide +kernel
theorem active_04_12 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_12 entry04 = true := by decide +kernel
theorem active_04_14 : ActiveState.check 72 [4,28,30,32,34,39] NumericalData.group04 IntegerTables.window04_14 entry04 = true := by decide +kernel

end Jacobson.Certificate.Stationarity.IntegerMixedStates
