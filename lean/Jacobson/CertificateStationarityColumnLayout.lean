import Jacobson.CertificateStationarityColumns
import Jacobson.CertificateStationarityObjective
import Jacobson.CertificateStationarityFeeSource
import Jacobson.CertificateStationarityTuran
import Jacobson.CertificateStationarityProjectedSemantics
import Jacobson.CertificateStationarityLocalSource
import Jacobson.CertificateStationarityComponentRows

namespace Jacobson.Certificate.Stationarity.RawExpansion

open Orbits Local Columns
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Column order in the stationary certificate. The final eight rows have degree three. -/
noncomputable def sourceParts (i : Nat) : Row :=
  let localTerm := LocalSource.rows[i]?.getD default
  let condition := SourceRows.conditionRows[i]?.getD default
  if i < 156 then
    let mask := UniversalLower.hostCatalogue.masks[i]?.getD 0
    ⟨i, [objectiveRow mask, FeeSource.rows[i]?.getD default, ProjectedRows.rawRows[i]?.getD default,
      localTerm, condition, SourceRows.rootedRows[i]?.getD default, SourceRows.turanRow mask]⟩
  else ⟨i, [localTerm, condition]⟩

noncomputable def sourceLayout : List Row := (List.range 164).map sourceParts

private noncomputable def quad : List Row := sourceLayout.take 156
private noncomputable def cubic : List Row := sourceLayout.drop 156

private theorem quad_shape : ∀ row ∈ quad, row.2.length = 7 := by
  have h : quad.all (fun row => row.2.length == 7) = true := by decide +kernel
  exact fun row member => beq_iff_eq.mp (List.all_eq_true.mp h row member)

private theorem cubic_shape : ∀ row ∈ cubic, row.2.length = 2 := by
  have h : cubic.all (fun row => row.2.length == 2) = true := by decide +kernel
  exact fun row member => beq_iff_eq.mp (List.all_eq_true.mp h row member)

private theorem objective_align :
    column 0 quad = UniversalLower.hostCatalogue.masks.map objectiveRow := by rfl
private theorem fee_align : column 1 quad = FeeSource.rows := by rfl
private theorem projected_align : column 2 quad = ProjectedRows.rawRows := by rfl
private theorem local_align : column 3 quad ++ column 0 cubic = LocalSource.rows := by rfl
private theorem condition_align :
    column 4 quad ++ column 1 cubic = SourceRows.conditionRows.toList := by rfl
private theorem rooted_align : column 5 quad = SourceRows.rootedRows.toList := by rfl
private theorem turan_align :
    column 6 quad = UniversalLower.hostCatalogue.masks.map SourceRows.turanRow := by rfl

theorem source_column_decomposition (value : MomentFunction) :
    sumValues (sourceLayout.flatMap Prod.snd) value =
      sumValues (UniversalLower.hostCatalogue.masks.map objectiveRow) value +
      sumValues FeeSource.rows value +
      sumValues ProjectedRows.rawRows value +
      sumValues LocalSource.rows value +
      sumValues SourceRows.conditionRows.toList value +
      sumValues SourceRows.rootedRows.toList value +
      sumValues (UniversalLower.hostCatalogue.masks.map SourceRows.turanRow) value := by
  have split : sourceLayout = quad ++ cubic := (List.take_append_drop 156 sourceLayout).symm
  rw [split, List.flatMap_append, sumValues_append, sum_cols_seven _ _ quad_shape,
    sum_cols_two _ _ cubic_shape, objective_align, fee_align, projected_align, rooted_align, turan_align]
  have local_sum := (sumValues_append (column 3 quad) (column 0 cubic) value)
  have condition_sum := (sumValues_append (column 4 quad) (column 1 cubic) value)
  rw [local_align] at local_sum
  rw [condition_align] at condition_sum
  linarith only [local_sum, condition_sum]


#print axioms source_column_decomposition

end Jacobson.Certificate.Stationarity.RawExpansion
