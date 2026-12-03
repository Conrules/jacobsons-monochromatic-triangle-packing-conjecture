import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityLocal056To060
import Jacobson.CertificateStationarityLocal060To064
import Jacobson.CertificateStationarityLocal064To068
import Jacobson.CertificateStationarityLocal068To072
import Jacobson.CertificateStationarityLocal072To076
import Jacobson.CertificateStationarityLocal076To080

namespace Jacobson.Certificate.Stationarity.LocalSource.S056To080

open Orbits Local
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def witnessRows : List CompressedHost :=
  LocalRows.Batch56To60.rows ++ LocalRows.Batch60To64.rows ++ LocalRows.Batch64To68.rows ++ LocalRows.Batch68To72.rows ++ LocalRows.Batch72To76.rows ++ LocalRows.Batch76To80.rows

private theorem checked : witnessRows.all CompressedHost.checkDirect = true := by
  simp only [witnessRows, List.all_append, Bool.true_and, LocalRows.Batch56To60.rows_checked, LocalRows.Batch60To64.rows_checked, LocalRows.Batch64To68.rows_checked, LocalRows.Batch68To72.rows_checked, LocalRows.Batch72To76.rows_checked, LocalRows.Batch76To80.rows_checked]

private theorem source_split : rows.drop 56 = witnessRows.map CompressedHost.rawHost ++ rows.drop 80 := by rfl

theorem drop_le (v : MomentFunction) (h : SupportsFeasible v) :
    ((rows.drop 56).map fun r => r.rawValue v).sum ≤ ((rows.drop 80).map fun r => r.rawValue v).sum := by
  rw [source_split, List.map_append, List.sum_append, List.map_map]
  exact add_le_of_nonpos_left (compressedSum_nonpositive_direct witnessRows checked v h)

#print axioms drop_le

end Jacobson.Certificate.Stationarity.LocalSource.S056To080
