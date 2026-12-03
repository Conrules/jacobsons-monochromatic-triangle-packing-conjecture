import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal158To159
import Jacobson.CertificateStationarityLocal159To160

namespace Jacobson.Certificate.Stationarity.LocalSource.S158To160

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch158To159.rows ++ LocalRows.Batch159To160.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch158To159.rows_checked, LocalRows.Batch159To160.rows_checked]

private theorem source_split : rows.drop 158 = witnessRows.map CompressedHost.rawHost ++ rows.drop 160 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 158).map fun r => r.rawValue v).sum ≤ ((rows.drop 160).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S158To160
