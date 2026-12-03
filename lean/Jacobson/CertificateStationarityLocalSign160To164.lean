import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal160To161
import Jacobson.CertificateStationarityLocal161To162
import Jacobson.CertificateStationarityLocal162To163
import Jacobson.CertificateStationarityLocal163To164

namespace Jacobson.Certificate.Stationarity.LocalSource.S160To164

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch160To161.rows ++ LocalRows.Batch161To162.rows ++ LocalRows.Batch162To163.rows ++ LocalRows.Batch163To164.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch160To161.rows_checked, LocalRows.Batch161To162.rows_checked, LocalRows.Batch162To163.rows_checked, LocalRows.Batch163To164.rows_checked]

private theorem source_split : rows.drop 160 = witnessRows.map CompressedHost.rawHost ++ rows.drop 164 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 160).map fun r => r.rawValue v).sum ≤ ((rows.drop 164).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S160To164
