import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal104To108
import Jacobson.CertificateStationarityLocal108To112
import Jacobson.CertificateStationarityLocal112To116
import Jacobson.CertificateStationarityLocal116To120
import Jacobson.CertificateStationarityLocal120To124
import Jacobson.CertificateStationarityLocal124To128

namespace Jacobson.Certificate.Stationarity.LocalSource.S104To128

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch104To108.rows ++ LocalRows.Batch108To112.rows ++ LocalRows.Batch112To116.rows ++ LocalRows.Batch116To120.rows ++ LocalRows.Batch120To124.rows ++ LocalRows.Batch124To128.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch104To108.rows_checked, LocalRows.Batch108To112.rows_checked, LocalRows.Batch112To116.rows_checked, LocalRows.Batch116To120.rows_checked, LocalRows.Batch120To124.rows_checked, LocalRows.Batch124To128.rows_checked]

private theorem source_split : rows.drop 104 = witnessRows.map CompressedHost.rawHost ++ rows.drop 128 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 104).map fun r => r.rawValue v).sum ≤ ((rows.drop 128).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S104To128
