import Jacobson.CertificateStationarityLocalSign000To012
import Jacobson.CertificateStationarityLocalSign012To032
import Jacobson.CertificateStationarityLocalSign032To056
import Jacobson.CertificateStationarityLocalSign056To080
import Jacobson.CertificateStationarityLocalSign080To104
import Jacobson.CertificateStationarityLocalSign104To128
import Jacobson.CertificateStationarityLocalSign128To152
import Jacobson.CertificateStationarityLocalSign152To156
import Jacobson.CertificateStationarityLocalSign156To158
import Jacobson.CertificateStationarityLocalSign158To160
import Jacobson.CertificateStationarityLocalSign160To164

namespace Jacobson.Certificate.Stationarity.LocalSource

open Local Orbits

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem nonpositive (v : MomentFunction) (h : SupportsFeasible v) :
    (rows.map fun r => r.rawValue v).sum ≤ 0 := by
  have last : rows.drop 164 = [] := by rfl
  calc
    _ ≤ ((rows.drop 12).map fun r => r.rawValue v).sum := S000To012.drop_le v h
    _ ≤ ((rows.drop 32).map fun r => r.rawValue v).sum := S012To032.drop_le v h
    _ ≤ ((rows.drop 56).map fun r => r.rawValue v).sum := S032To056.drop_le v h
    _ ≤ ((rows.drop 80).map fun r => r.rawValue v).sum := S056To080.drop_le v h
    _ ≤ ((rows.drop 104).map fun r => r.rawValue v).sum := S080To104.drop_le v h
    _ ≤ ((rows.drop 128).map fun r => r.rawValue v).sum := S104To128.drop_le v h
    _ ≤ ((rows.drop 152).map fun r => r.rawValue v).sum := S128To152.drop_le v h
    _ ≤ ((rows.drop 156).map fun r => r.rawValue v).sum := S152To156.drop_le v h
    _ ≤ ((rows.drop 158).map fun r => r.rawValue v).sum := S156To158.drop_le v h
    _ ≤ ((rows.drop 160).map fun r => r.rawValue v).sum := S158To160.drop_le v h
    _ ≤ ((rows.drop 164).map fun r => r.rawValue v).sum := S160To164.drop_le v h
    _ = 0 := by simp only [last, List.map_nil, List.sum_nil]

end Jacobson.Certificate.Stationarity.LocalSource
