import Jacobson.CertificateStationarityColumnLayout
import Jacobson.CertificateStationarityFeeSemantics
import Jacobson.CertificateSourceResidualReduction

namespace Jacobson.Certificate.Stationarity

open Flags Orbits Local Sampling Relabeling MeasureTheory MomentLimit StationaryDegree

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem layout_le_residual_add_local (E : Example) [MeasurableSpace E.V] [MeasurableSingletonClass E.V]
    (hFee : ∀ c, E.model.fee c = 1/10) :
    let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
    ((RawExpansion.sourceLayout.flatMap Prod.snd).map fun r => r.rawValue v).sum ≤
      (objectiveAndConditions E.model + rootedSum E.model) + (LocalSource.rows.map fun r => r.rawValue v).sum := by
  haveI : Nonempty E.V := by
    by_contra hn
    letI : IsEmpty E.V := not_nonempty_iff.mp hn
    have total := E.model.vertexMass_total
    simp at total
  let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
  let ev (rows : List RawHost) := (rows.map fun row => row.rawValue v).sum
  let localRows := LocalSource.rows
  let objs := UniversalLower.hostCatalogue.masks.map objectiveRow
  let globalRows := UniversalLower.hostCatalogue.masks.map SourceRows.turanRow
  have split := RawExpansion.source_column_decomposition v
  rw [SourceRows.fee_source_exact] at split
  change ev (RawExpansion.sourceLayout.flatMap Prod.snd) = ev objs + ev SourceRows.feeRows + ev ProjectedRows.rawRows +
    ev localRows + ev SourceRows.conditionRows.toList + ev SourceRows.rootedRows.toList + ev globalRows at split
  have fee : ev SourceRows.feeRows = 0 := SourceRows.actual_fee_rows_zero E.model hFee
  have projected : ev ProjectedRows.rawRows ≤ 0 := ProjectedRows.projected_raw_actual_nonpositive E.model
  have globalSign : ev globalRows ≤ 0 := SourceRows.actual_turan_rows_nonpositive E.model hFee
  change ev (RawExpansion.sourceLayout.flatMap Prod.snd) ≤ (((UniversalLower.hostCatalogue.masks.map fun m => (objectiveRow m).rawValue v).sum +
    ev SourceRows.conditionRows.toList) + ev SourceRows.rootedRows.toList) + ev localRows
  have objectiveForm : ev objs =
      (UniversalLower.hostCatalogue.masks.map fun m => (objectiveRow m).rawValue v).sum := by
    simp only [ev,objs,List.map_map,Function.comp_def]
  rw [← objectiveForm, split]
  linarith only [fee,projected,globalSign]

#print axioms layout_le_residual_add_local

end Jacobson.Certificate.Stationarity
