import Jacobson.CertificateStationarityRawExpansion
import Jacobson.CertificateStationarityReduction
import Jacobson.CertificateStationarityLayoutResidual

namespace Jacobson.Certificate.Stationarity

open Flags Orbits Local Sampling Relabeling MeasureTheory MomentLimit StationaryDegree

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem raw_le_residual_add_local (E : Example) [MeasurableSpace E.V] [MeasurableSingletonClass E.V]
    (hFee : ∀ c, E.model.fee c = 1/10) :
    let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
    (rawHosts.toList.map fun r => r.rawValue v).sum ≤
      (objectiveAndConditions E.model + rootedSum E.model) + (LocalSource.rows.map fun r => r.rawValue v).sum := by
  let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
  exact (RawExpansion.raw_eq_source_layout v).le.trans (layout_le_residual_add_local E hFee)

private theorem positive_of_total_bound {raw residual localValue tolerance : ℝ}
    (bound : raw ≤ residual + localValue) (lower : tolerance < raw) (upper : localValue ≤ tolerance) :
    0 < residual := by linarith

theorem original_residual_positive_of_bounds (E : Example) [MeasurableSpace E.V] [MeasurableSingletonClass E.V]
    (hFee : ∀ c, E.model.fee c = 1/10)
    (tolerance : ℝ)
    (rawLower : let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
      tolerance < (rawHosts.toList.map fun row => row.rawValue v).sum)
    (localSign : let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
      (LocalSource.rows.map fun row => row.rawValue v).sum ≤ tolerance) :
    0 < objectiveAndConditions E.model + rootedSum E.model := by
  exact positive_of_total_bound (raw_le_residual_add_local E hFee) rawLower localSign

theorem original_residual_positive_of_local_sign (E : Example) [MeasurableSpace E.V] [MeasurableSingletonClass E.V]
    (hFee : ∀ c, E.model.fee c = 1/10)
    (localSign : let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
      (LocalSource.rows.map fun row => row.rawValue v).sum ≤ 0) :
    0 < objectiveAndConditions E.model + rootedSum E.model := by
  exact original_residual_positive_of_bounds E hFee 0 (actual_raw_positive E.model) localSign

#print axioms raw_le_residual_add_local
#print axioms original_residual_positive_of_local_sign

end Jacobson.Certificate.Stationarity
