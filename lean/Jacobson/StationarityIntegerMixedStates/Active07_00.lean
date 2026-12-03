import Jacobson.StationarityIntegerMixedStates.Entry07
import Jacobson.StationarityIntegerTables.Grids07
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_07_00 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_00 entry07 = true := by decide +kernel
theorem active_07_02 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_02 entry07 = true := by decide +kernel
theorem active_07_04 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_04 entry07 = true := by decide +kernel
theorem active_07_06 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_06 entry07 = true := by decide +kernel
theorem active_07_08 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_08 entry07 = true := by decide +kernel
theorem active_07_10 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_10 entry07 = true := by decide +kernel
theorem active_07_12 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_12 entry07 = true := by decide +kernel
theorem active_07_14 : ActiveState.check 72 [7,61] NumericalData.group07 IntegerTables.window07_14 entry07 = true := by decide +kernel

end Jacobson.Certificate.Stationarity.IntegerMixedStates
