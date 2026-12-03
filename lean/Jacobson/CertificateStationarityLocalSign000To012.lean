import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal000To004
import Jacobson.CertificateStationarityLocal004To008
import Jacobson.CertificateStationarityLocal008To012

namespace Jacobson.Certificate.Stationarity.LocalSource.S000To012

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch0To4.rows ++ LocalRows.Batch4To8.rows ++ LocalRows.Batch8To12.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch0To4.rows_checked, LocalRows.Batch4To8.rows_checked, LocalRows.Batch8To12.rows_checked]

private theorem source_split : rows.drop 0 = witnessRows.map CompressedHost.rawHost ++ rows.drop 12 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 0).map fun r => r.rawValue v).sum ≤ ((rows.drop 12).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S000To012
