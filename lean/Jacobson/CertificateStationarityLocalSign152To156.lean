import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal152To156

namespace Jacobson.Certificate.Stationarity.LocalSource.S152To156

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch152To156.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch152To156.rows_checked]

private theorem source_split : rows.drop 152 = witnessRows.map CompressedHost.rawHost ++ rows.drop 156 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 152).map fun r => r.rawValue v).sum ≤ ((rows.drop 156).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S152To156
