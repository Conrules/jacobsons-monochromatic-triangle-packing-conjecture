import Jacobson.CertificateUniversalVarianceExpansion

/-! A same-model upper error in the rooted sum suffices for the universal
variance bound. All six terms continue to use the original raw expansion. -/
namespace Jacobson.Certificate.UniversalVariance

open Orbits Local Sampling Relabeling MeasureTheory

set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem representative_masks :
    maps.map GroupMap.mask = UniversalLower.maps.map GroupMap.mask := by decide +kernel

theorem variance_lt_of_rooted_allowance {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (hfees : ∀ c, M.fee c = 1/10)
    (error : ℝ)
    (hroot : let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
      (rootedRows.map fun h => h.rawValue v).sum ≤ (objectiveScale : ℝ)*error) :
    M.weightVariance < (3297:ℝ)/1000000 + error := by
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  have box := UniversalLower.actual_box M.sampler M.seedMeasure
  have mass : 0 < sumMass groups (groupMass maps v) := by
    rw [← maps_orbit, sumMass_eq]
    change 0 < (maps.map ((fun m => v ⟨m,[]⟩) ∘ GroupMap.mask)).sum
    rw [← List.map_map, representative_masks, List.map_map]
    exact UniversalLower.group_positive M.sampler_feasible
  have pos := mass.trans_le (evaluateGroups_lower groups (groupMass maps v) (groupMoment maps v)
    groups_checked (groupMass_nonnegative maps v box) (groupMoment_box maps v box))
  rw [evaluate_eq_raw v (UniversalLower.actual_invariant M.sampler_feasible),exact_decomposition] at pos
  have feasible := classMoment_supportsFeasible M.sampler M.seedMeasure
    (model_mask_feasible M.sampler_feasible)
    (model_mask_feasible (Cost.UniversalLower.swap_feasible M.sampler_feasible))
  have loc := LocalRows.rows_nonpositive v feasible
  have proj := ProjectedWeights.UniversalVariance.nonpositive v feasible
  have turan := actual_turan_nonpositive M hfees
  have objective := actual_variance_objective M
  have fee := SourceRows.actual_variance_fee_zero M hfees
  have rows := ProjectedRows.projected_raw_actual M
  let L := ((LocalRows.rows.map CompressedHost.rawHost).map fun r => r.rawValue v).sum
  change L ≤ 0 at loc
  change 0 < ((UniversalLower.hostCatalogue.masks.map objectiveRow).map fun r => r.rawValue v).sum
    + (SourceRows.feeRows.map fun r => r.rawValue v).sum
    + (ProjectedRows.rawRows.map fun r => r.rawValue v).sum + L
    + (rootedRows.map fun r => r.rawValue v).sum
    + ((UniversalLower.hostCatalogue.masks.map turanRow).map fun r => r.rawValue v).sum at pos
  rw [fee, rows] at pos
  rw [List.map_map] at pos
  change (UniversalLower.hostCatalogue.masks.map (fun m => (objectiveRow m).rawValue v)).sum = _ at objective
  dsimp only [Function.comp_def] at pos
  rw [objective] at pos
  dsimp only at hroot turan
  have strict : 0 < (objectiveScale : ℝ)*((3297:ℝ)/1000000 - M.weightVariance) +
      (objectiveScale : ℝ)*error := by linarith only [pos,loc,proj,turan,hroot]
  have fact : 0 < (objectiveScale : ℝ)*((3297:ℝ)/1000000 + error - M.weightVariance) := by
    linarith only [strict]
  exact sub_pos.mp (pos_of_mul_pos_right fact (by norm_num [objectiveScale]))

theorem variance_lt_universal_target_of_allowance {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (hfees : ∀ c, M.fee c = 1/10)
    (hroot : let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
      (rootedRows.map fun h => h.rawValue v).sum ≤ (objectiveScale : ℝ)*(62/100000 : ℝ)) :
    M.weightVariance < (393:ℝ)/100000 := by
  exact (variance_lt_of_rooted_allowance M hfees _ hroot).trans (by norm_num)

#print axioms variance_lt_universal_target_of_allowance

end Jacobson.Certificate.UniversalVariance
