import Jacobson.CertificateStationarityObjective
import Jacobson.CertificateStationarityOrbitBatches

/-! Apply the positive grouped residual on the actual moments of a
single finite model. -/
namespace Jacobson.Certificate.Stationarity

open Orbits Sampling Local MeasureTheory Relabeling

private theorem representatives_align :
    maps.map GroupMap.mask = UniversalLower.maps.map GroupMap.mask := by
  decide +kernel

theorem actual_raw_positive {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    (rawHosts.toList.map fun r => r.rawValue
      (coordinateMoment (classMoment M.sampler M.seedMeasure))).sum > 0 := by
  let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
  have hBox := UniversalLower.actual_box M.sampler M.seedMeasure
  have hMass : 0 < sumMass groups (groupMass maps moments) := by
    rw [← maps_orbit,sumMass_eq]
    change 0 < (maps.map ((fun m => moments ⟨m, []⟩) ∘ GroupMap.mask)).sum
    rw [← List.map_map,representatives_align,List.map_map]
    exact UniversalLower.group_positive M.sampler_feasible
  rw [← evaluate_eq_raw _ (UniversalLower.actual_invariant M.sampler_feasible)]
  exact hMass.trans_le (evaluateGroups_lower _ _ _ groups_checked
    (groupMass_nonnegative maps moments hBox) (groupMoment_box maps moments hBox))

/-- A sign check for the rows left after subtracting the objective
suffices for the stationarity bound on this finite model. -/
theorem variance_lt_of_actual_residual {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hResidual :
      let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
      (rawHosts.toList.map fun r => r.rawValue moments).sum ≤
        (UniversalLower.hostCatalogue.masks.map fun m => (objectiveRow m).rawValue moments).sum) :
    M.weightVariance < (219:ℝ)/125000 := by
  have hObjective := (actual_raw_positive M).trans_le hResidual
  rw [actual_variance_objective M] at hObjective
  exact sub_pos.mp (pos_of_mul_pos_right hObjective (by norm_num [objectiveScale]))

#print axioms actual_raw_positive
#print axioms variance_lt_of_actual_residual

end Jacobson.Certificate.Stationarity
