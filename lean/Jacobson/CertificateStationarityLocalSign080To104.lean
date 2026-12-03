import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal080To084
import Jacobson.CertificateStationarityLocal084To088
import Jacobson.CertificateStationarityLocal088To092
import Jacobson.CertificateStationarityLocal092To096
import Jacobson.CertificateStationarityLocal096To100
import Jacobson.CertificateStationarityLocal100To104

namespace Jacobson.Certificate.Stationarity.LocalSource.S080To104

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch80To84.rows ++ LocalRows.Batch84To88.rows ++ LocalRows.Batch88To92.rows ++ LocalRows.Batch92To96.rows ++ LocalRows.Batch96To100.rows ++ LocalRows.Batch100To104.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch80To84.rows_checked, LocalRows.Batch84To88.rows_checked, LocalRows.Batch88To92.rows_checked, LocalRows.Batch92To96.rows_checked, LocalRows.Batch96To100.rows_checked, LocalRows.Batch100To104.rows_checked]

private theorem source_split : rows.drop 80 = witnessRows.map CompressedHost.rawHost ++ rows.drop 104 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 80).map fun r => r.rawValue v).sum ≤ ((rows.drop 104).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S080To104
