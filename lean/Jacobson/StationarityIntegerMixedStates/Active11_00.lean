import Jacobson.StationarityIntegerMixedStates.Entry11
import Jacobson.StationarityIntegerTables.Grids11
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateActiveStateKernel

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem active_11_00 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_00 entry11 = true := by decide +kernel
theorem active_11_02 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_02 entry11 = true := by decide +kernel
theorem active_11_04 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_04 entry11 = true := by decide +kernel
theorem active_11_06 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_06 entry11 = true := by decide +kernel
theorem active_11_08 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_08 entry11 = true := by decide +kernel
theorem active_11_10 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_10 entry11 = true := by decide +kernel
theorem active_11_12 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_12 entry11 = true := by decide +kernel
theorem active_11_14 : ActiveState.check 72 [11] NumericalData.group11 IntegerTables.window11_14 entry11 = true := by decide +kernel

end Jacobson.Certificate.Stationarity.IntegerMixedStates
