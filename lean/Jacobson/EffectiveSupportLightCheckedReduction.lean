import Jacobson.EffectiveSupportLightExactInputs
import Jacobson.EffectiveSupportLightRootedInputs
import Jacobson.EffectiveSupportOrbitMass
import Jacobson.CertificateCubicLocalCheck

/-! The light-pentagon bound on actual finite models, with only the
integer transport, local coefficients, and block decomposition supplied. -/
namespace Jacobson.Certificate.LightPentagon.SourceRows

open Orbits Local Sampling Relabeling MeasureTheory
open Jacobson.MomentLimit Jacobson.EffectiveSupport.Sampling

theorem light_score_of_checked_rows (S : Example) [Nonempty S.V] [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] (hFee : ∀ c, S.model.fee c = 1/10)
    (maps : List GroupMap) (localRows : List CompressedHost)
    (hMaps : maps.all GroupMap.check = true)
    (hOrbits : maps.map GroupMap.orbit = groups)
    (hMass : maps.all GroupMap.massPlanCheck = true)
    (hMasks : (maps.flatMap (fun g => g.sources.map RawHost.mask)).Perm
      UniversalLower.hostCatalogue.masks)
    (hLocal : localRows.all CompressedHost.checkDirect = true)
    (hRoot : (rootedRows.map (fun r => r.rawValue
      (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure)))).sum ≤ 0)
    (hSplit : ∀ value : MomentFunction,
      (maps.map (fun g => g.rawValue value)).sum =
        (objectiveRows.map (fun r => r.rawValue value)).sum +
        (localRows.map (fun r => r.rawHost.rawValue value)).sum +
        (feeRows.map (fun r => r.rawValue value)).sum +
        (rootedRows.map (fun r => r.rawValue value)).sum) :
    (2184949338239110349:ℝ)/120000000000000000000 ≤ S.meanPentagonScore (1/10) := by
  let K := S.model.sampler
  let μ := S.model.seedMeasure
  let v := coordinateMoment (classMoment K μ)
  let loc := (localRows.map (fun r => r.rawHost.rawValue v)).sum
  let root := (rootedRows.map (fun r => r.rawValue v)).sum
  have hInvariant := UniversalLower.actual_invariant S.model.sampler_feasible
  have hFeasible := classMoment_supportsFeasible K μ (model_mask_feasible S.model.sampler_feasible)
    (model_mask_feasible (Cost.UniversalLower.swap_feasible S.model.sampler_feasible))
  have hl : loc ≤ 0 := compressedSum_nonpositive_direct localRows hLocal v hFeasible
  have hr : root ≤ 0 := hRoot
  have hHalf : sumMass groups (groupMass maps v) = (1:ℝ)/2 := by
    have h := true_mass_twice maps v hInvariant hMaps hMass
    rw [(hMasks.map (fun m => v ⟨m,[]⟩)).sum_eq,
      class_mass_total S.model.sampler_feasible UniversalLower.hostCatalogue,hOrbits] at h
    linarith only [h]
  have hEval := evaluateGroups_eq_rawValue maps hMaps v hInvariant
  rw [hOrbits,hSplit v,actual_light_objective S,actual_light_fee_zero S hFee,add_zero] at hEval
  have hObjective : evaluateGroups groups (groupMass maps v) (groupMoment maps v) =
      (objectiveScale:ℝ)*S.meanPentagonScore (1/10)+(loc+root) := by
    rw [hEval]
    change _ + loc + root = _
    ring
  exact score_ge_of_expansion (groupMass maps v) (groupMoment maps v) _ _
    (groupMass_nonnegative maps v (UniversalLower.actual_box K μ))
    (groupMoment_box maps v (UniversalLower.actual_box K μ))
    hHalf hObjective (add_nonpos hl hr)

theorem light_score_of_checked_coefficients (S : Example) [Nonempty S.V] [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] (hFee : ∀ c, S.model.fee c = 1/10)
    (maps : List GroupMap) (localRows : List CompressedHost)
    (hMaps : maps.all GroupMap.check = true)
    (hOrbits : maps.map GroupMap.orbit = groups)
    (hMass : maps.all GroupMap.massPlanCheck = true)
    (hMasks : (maps.flatMap (fun g => g.sources.map RawHost.mask)).Perm
      UniversalLower.hostCatalogue.masks)
    (hLocal : localRows.all CompressedHost.checkDirect = true)
    (hRoot : ExactRootedReconstruction)
    (hSplit : ∀ value : MomentFunction,
      (maps.map (fun g => g.rawValue value)).sum =
        (objectiveRows.map (fun r => r.rawValue value)).sum +
        (localRows.map (fun r => r.rawHost.rawValue value)).sum +
        (feeRows.map (fun r => r.rawValue value)).sum +
        (rootedRows.map (fun r => r.rawValue value)).sum) :
    (2184949338239110349:ℝ)/120000000000000000000 ≤ S.meanPentagonScore (1/10) :=
  light_score_of_checked_rows S hFee maps localRows hMaps hOrbits hMass hMasks hLocal
    (exact_rooted_rows_actual_nonpositive S hRoot) hSplit

#print axioms light_score_of_checked_rows
#print axioms light_score_of_checked_coefficients

end Jacobson.Certificate.LightPentagon.SourceRows
