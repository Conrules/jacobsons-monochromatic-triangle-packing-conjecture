import Jacobson.CertificateRootedStateComparison
import Jacobson.CertificateUniversalVarianceRootGroups
import Jacobson.UniversalVarianceIntegerTables.Grids00
import Jacobson.UniversalVarianceIntegerTables.Entry00

namespace Jacobson.Certificate.UniversalVariance.IntegerTables
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem window00_00_checked : checkWindowPacked 100 NumericalData.group00 window00_00 entry00 = true := by
  decide +kernel

end Jacobson.Certificate.UniversalVariance.IntegerTables
