import Jacobson.StationarityIntegerMixedStates.Entry05
import Jacobson.StationarityIntegerTables.Grids05
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_05_00 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_00 entry05 = true := by decide +kernel
theorem active_05_02 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_02 entry05 = true := by decide +kernel
theorem active_05_04 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_04 entry05 = true := by decide +kernel
theorem active_05_06 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_06 entry05 = true := by decide +kernel
theorem active_05_08 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_08 entry05 = true := by decide +kernel
theorem active_05_10 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_10 entry05 = true := by decide +kernel
theorem active_05_12 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_12 entry05 = true := by decide +kernel
theorem active_05_14 : ActiveState.check 72 [5,42,50] NumericalData.group05 IntegerTables.window05_14 entry05 = true := by decide +kernel

end Jacobson.Certificate.Stationarity.IntegerMixedStates
