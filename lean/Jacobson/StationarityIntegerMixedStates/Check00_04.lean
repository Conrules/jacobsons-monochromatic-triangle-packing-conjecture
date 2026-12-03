import Jacobson.StationarityIntegerMixedStates.Entry00
import Jacobson.StationarityIntegerTables.Grids00
import Jacobson.CertificateStationarityRootGroups
import Jacobson.CertificateRootedStateComparison
import Jacobson.StationarityIntegerTables.Check00_04

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem checked00_04 : checkWindowPacked 100 NumericalData.group00 IntegerTables.window00_04 entry00 = true := by
  exact IntegerTables.window00_04_checked

end Jacobson.Certificate.Stationarity.IntegerMixedStates
