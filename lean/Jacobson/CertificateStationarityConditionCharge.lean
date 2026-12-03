import Jacobson.CertificateStationarityConditionChargeData
import Jacobson.EffectiveSupportOrbitMass
import Jacobson.CertificateUniversalLowerSemantics

/-! On one finite model, the host catalogue bounds every remainder
moment by one. The exact coefficient charge therefore applies. -/
namespace Jacobson.Certificate.Stationarity.ConditionCharge

open MomentLimit Orbits Local Assembly Sampling Relabeling MeasureTheory

theorem conditionRows_le_of_degree_nonpositive (S : Example)
    [MeasurableSpace S.V] [MeasurableSingletonClass S.V] (checked : SourceChecked)
    (degree_nonpositive :
      let value := coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)
      (Degree.degreeRows.toList.map fun r => r.rawValue value).sum ≤ 0) :
    let value := coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)
    (SourceRows.conditionRows.toList.map fun r => r.rawValue value).sum ≤
      (objectiveScale : ℝ)/1000000000 := by
  let value := coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)
  have box := UniversalLower.actual_box S.model.sampler S.model.seedMeasure
  have total := class_mass_total S.model.sampler_feasible UniversalLower.hostCatalogue
  have mass (mask : Nat) (member : mask ∈ UniversalLower.hostCatalogue.masks) :
      value ⟨mask, []⟩ ≤ 1 := by
    refine (List.single_le_sum ?_ _ (List.mem_map_of_mem member)).trans_eq total
    intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    exact (box m []).1
  have le_charge := sum_le_charge chargedRows value (fun row member m => by
    have accepted := List.all_eq_true.mp checked.2.1 row member
    have inCatalogue := List.contains_iff_mem.mp accepted
    exact ⟨(box row.mask m).1, (box row.mask m).2.trans (mass row.mask inCatalogue)⟩)
  have charge_limit :
      ((chargedRows.map rowCharge).sum : ℝ) ≤ (objectiveScale : ℝ)/1000000000 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).2
    exact_mod_cast checked.2.2
  change (SourceRows.conditionRows.toList.map fun r => r.rawValue value).sum ≤ _
  rw [split_value _ _ checked.1]
  change (Degree.degreeRows.toList.map fun r => r.rawValue value).sum +
    (chargedRows.map fun r => r.rawValue value).sum ≤ _
  exact (add_le_add degree_nonpositive (le_charge.trans charge_limit)).trans_eq (zero_add _)

#print axioms conditionRows_le_of_degree_nonpositive

end Jacobson.Certificate.Stationarity.ConditionCharge
