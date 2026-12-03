import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal032To036
import Jacobson.CertificateStationarityLocal036To040
import Jacobson.CertificateStationarityLocal040To044
import Jacobson.CertificateStationarityLocal044To048
import Jacobson.CertificateStationarityLocal048To052
import Jacobson.CertificateStationarityLocal052To056

namespace Jacobson.Certificate.Stationarity.LocalSource.S032To056

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch32To36.rows ++ LocalRows.Batch36To40.rows ++ LocalRows.Batch40To44.rows ++ LocalRows.Batch44To48.rows ++ LocalRows.Batch48To52.rows ++ LocalRows.Batch52To56.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch32To36.rows_checked, LocalRows.Batch36To40.rows_checked, LocalRows.Batch40To44.rows_checked, LocalRows.Batch44To48.rows_checked, LocalRows.Batch48To52.rows_checked, LocalRows.Batch52To56.rows_checked]

private theorem source_split : rows.drop 32 = witnessRows.map CompressedHost.rawHost ++ rows.drop 56 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 32).map fun r => r.rawValue v).sum ≤ ((rows.drop 56).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S032To056
