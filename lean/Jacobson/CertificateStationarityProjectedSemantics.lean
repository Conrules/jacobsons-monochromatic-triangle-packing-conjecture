import Jacobson.CertificateStationarityProjectedBatches
import Jacobson.CertificateProjectedRowsSemantics

/-! The checked stationarity coefficient blocks are nonpositive on the
actual moment table of a single finite model. -/
namespace Jacobson.Certificate.Stationarity.ProjectedRows

open Orbits Local Sampling Relabeling MeasureTheory

def rawRows : List RawHost := Certificate.ProjectedRows.rawRows indexed

theorem projected_raw_actual {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
    (rawRows.map fun r => r.rawValue moments).sum =
      ProjectedWeights.weightedSum moments ProjectedWeights.Stationarity.assignments :=
  Certificate.ProjectedRows.projected_raw_actual _ indexed
    ProjectedWeights.Stationarity.assignments_checked checked indices M

theorem projected_raw_actual_nonpositive {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
    (rawRows.map fun r => r.rawValue moments).sum ≤ 0 := by
  have feasible := M.sampler_feasible
  have support := classMoment_supportsFeasible M.sampler M.seedMeasure
    (model_mask_feasible feasible) (model_mask_feasible (Cost.UniversalLower.swap_feasible feasible))
  dsimp only
  rw [projected_raw_actual M]
  exact ProjectedWeights.Stationarity.nonpositive _ support

#print axioms projected_raw_actual_nonpositive

end Jacobson.Certificate.Stationarity.ProjectedRows
