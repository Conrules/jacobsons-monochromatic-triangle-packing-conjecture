import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal012To016
import Jacobson.CertificateStationarityLocal016To020
import Jacobson.CertificateStationarityLocal020To024
import Jacobson.CertificateStationarityLocal024To028
import Jacobson.CertificateStationarityLocal028To032

namespace Jacobson.Certificate.Stationarity.LocalSource.S012To032

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch12To16.rows ++ LocalRows.Batch16To20.rows ++ LocalRows.Batch20To24.rows ++ LocalRows.Batch24To28.rows ++ LocalRows.Batch28To32.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch12To16.rows_checked, LocalRows.Batch16To20.rows_checked, LocalRows.Batch20To24.rows_checked, LocalRows.Batch24To28.rows_checked, LocalRows.Batch28To32.rows_checked]

private theorem source_split : rows.drop 12 = witnessRows.map CompressedHost.rawHost ++ rows.drop 32 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 12).map fun r => r.rawValue v).sum ≤ ((rows.drop 32).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S012To032
