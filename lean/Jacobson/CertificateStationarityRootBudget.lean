import Jacobson.CertificateStationarityConditionChargeCheck
import Jacobson.CertificateStationarityConditionCharge
import Jacobson.CertificateStationarityObjective

namespace Jacobson.Certificate.Stationarity

open Orbits Local Sampling Relabeling MeasureTheory MomentLimit

/-- The normalized budgets for the rooted and non-degree condition rows
fit inside the stationary target gap on the same actual model. -/
theorem variance_lt_of_root_budget (E : Example) [MeasurableSpace E.V]
    [MeasurableSingletonClass E.V]
    (degreeNonpositive : let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
      (Degree.degreeRows.toList.map fun row => row.rawValue v).sum ≤ 0)
    (objectivePositive : let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
      0 < (UniversalLower.hostCatalogue.masks.map fun m => (objectiveRow m).rawValue v).sum +
        (SourceRows.conditionRows.toList.map fun row => row.rawValue v).sum +
        (objectiveScale : ℝ)*(7/1000000 : ℝ)) :
    E.model.weightVariance < (176 : ℝ)/100000 := by
  dsimp only at objectivePositive
  rw [actual_variance_objective E.model] at objectivePositive
  have charge := ConditionCharge.conditionRows_le_of_degree_nonpositive E ConditionCharge.source_checked
    degreeNonpositive
  dsimp only at charge
  have budget : (objectiveScale : ℝ)/1000000000 + (objectiveScale : ℝ)*(7/1000000) ≤
      (objectiveScale : ℝ)*(176/100000 - 219/125000) := by norm_num [objectiveScale]
  have h : 0 < (objectiveScale : ℝ)*(176/100000-E.model.weightVariance) := by
    linarith only [objectivePositive,charge,budget]
  exact sub_pos.mp (pos_of_mul_pos_right h (by norm_num [objectiveScale]))

#print axioms variance_lt_of_root_budget

end Jacobson.Certificate.Stationarity
