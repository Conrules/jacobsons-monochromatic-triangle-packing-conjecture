import Jacobson.CertificateStationarityResidualLocal
import Jacobson.CertificateStationarityLocalSourceSign

namespace Jacobson.Certificate.Stationarity

open Flags Orbits Local Sampling Relabeling MeasureTheory MomentLimit StationaryDegree

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem actual_local_rows_nonpositive (E : Example) [MeasurableSpace E.V] [MeasurableSingletonClass E.V] :
    let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
    (LocalSource.rows.map fun r => r.rawValue v).sum ≤ 0 := by
  let M := E.model
  have f := M.sampler_feasible
  exact LocalSource.nonpositive _ (classMoment_supportsFeasible M.sampler M.seedMeasure
    (model_mask_feasible f) (model_mask_feasible (Cost.UniversalLower.swap_feasible f)))

theorem original_residual_positive (E : Example) [MeasurableSpace E.V] [MeasurableSingletonClass E.V]
    (hFee : ∀ c, E.model.fee c = 1/10) :
    0 < objectiveAndConditions E.model + rootedSum E.model :=
  original_residual_positive_of_local_sign E hFee (actual_local_rows_nonpositive E)

end Jacobson.Certificate.Stationarity
