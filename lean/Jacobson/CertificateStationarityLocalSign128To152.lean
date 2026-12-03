import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal128To132
import Jacobson.CertificateStationarityLocal132To136
import Jacobson.CertificateStationarityLocal136To140
import Jacobson.CertificateStationarityLocal140To144
import Jacobson.CertificateStationarityLocal144To148
import Jacobson.CertificateStationarityLocal148To152

namespace Jacobson.Certificate.Stationarity.LocalSource.S128To152

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch128To132.rows ++ LocalRows.Batch132To136.rows ++ LocalRows.Batch136To140.rows ++ LocalRows.Batch140To144.rows ++ LocalRows.Batch144To148.rows ++ LocalRows.Batch148To152.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch128To132.rows_checked, LocalRows.Batch132To136.rows_checked, LocalRows.Batch136To140.rows_checked, LocalRows.Batch140To144.rows_checked, LocalRows.Batch144To148.rows_checked, LocalRows.Batch148To152.rows_checked]

private theorem source_split : rows.drop 128 = witnessRows.map CompressedHost.rawHost ++ rows.drop 152 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 128).map fun r => r.rawValue v).sum ≤ ((rows.drop 152).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S128To152
