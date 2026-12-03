import Jacobson.CertificateStationarityComponentBatches
import Jacobson.CertificateStationarityColumnLayout

namespace Jacobson.Certificate.Stationarity.RawExpansion

open Orbits Local Columns
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem flat_parts (rows : List Row) (value : MomentFunction) :
    sumValues (rows.flatMap Prod.snd) value = (rows.map fun row => sumValues row.2 value).sum := by
  induction rows with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.flatMap_cons, sumValues_append, ih, List.map_cons, List.sum_cons]

private theorem raw_sum (value : MomentFunction) :
    sumValues (components.flatMap Prod.snd) value = sumValues rawHosts.toList value := by
  rw [flat_parts]
  have h : (components.map fun row => sumValues row.2 value) =
      (components.map fun row => (rawHosts[row.1]?.getD default).rawValue value) := by
    apply List.map_congr_left
    intro row member
    exact (source_row_expansion row member value).symm
  rw [h]
  change (components.map ((fun i : Nat => (rawHosts[i]?.getD default).rawValue value) ∘ Prod.fst)).sum = _
  rw [← List.map_map, components_indexed]
  unfold sumValues
  rw [← Orbits.map_range_getD rawHosts, List.map_map]
  simp only [Function.comp_def]

private theorem canonical_layout : components = sourceLayout := by rfl

theorem raw_eq_source_layout (value : MomentFunction) :
    sumValues rawHosts.toList value = sumValues (sourceLayout.flatMap Prod.snd) value := by
  rw [← raw_sum, canonical_layout]

theorem exact_stationarity_decomposition (value : MomentFunction) :
    sumValues rawHosts.toList value =
      sumValues (UniversalLower.hostCatalogue.masks.map objectiveRow) value +
      sumValues FeeSource.rows value +
      sumValues ProjectedRows.rawRows value +
      sumValues LocalSource.rows value +
      sumValues SourceRows.conditionRows.toList value +
      sumValues SourceRows.rootedRows.toList value +
      sumValues (UniversalLower.hostCatalogue.masks.map SourceRows.turanRow) value :=
  (raw_eq_source_layout value).trans (source_column_decomposition value)

#print axioms raw_eq_source_layout
#print axioms exact_stationarity_decomposition

end Jacobson.Certificate.Stationarity.RawExpansion
