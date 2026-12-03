import Jacobson.CertificateRootedStateComparison
import Jacobson.CertificateStationarityRootGroups
import Jacobson.StationarityIntegerTables.Grids00
import Jacobson.StationarityIntegerTables.Entry00

namespace Jacobson.Certificate.Stationarity.IntegerTables
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem window00_00_checked : checkWindowPacked 100 NumericalData.group00 window00_00 entry00 = true := by
  decide +kernel

end Jacobson.Certificate.Stationarity.IntegerTables
