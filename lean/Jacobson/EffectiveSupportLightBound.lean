import Jacobson.EffectiveSupportLightCheckedReduction
import Jacobson.EffectiveSupportLightExactAssembly

namespace Jacobson.Certificate.LightPentagon.SourceRows

open Orbits Local Sampling Relabeling MeasureTheory
open Jacobson.MomentLimit Jacobson.EffectiveSupport.Sampling

private theorem light_mass_plans : maps.all GroupMap.massPlanCheck = true := by
  decide

private theorem raw_masks :
    rawHosts.toList.map RawHost.mask = UniversalLower.hostCatalogue.masks := by
  decide

private theorem exact_moment_split (value : MomentFunction) :
    (maps.map (fun g => g.rawValue value)).sum =
      (objectiveRows.map (fun r => r.rawValue value)).sum +
      (LocalRows.rows.map (fun r => r.rawHost.rawValue value)).sum +
      (feeRows.map (fun r => r.rawValue value)).sum +
      (rootedRows.map (fun r => r.rawValue value)).sum := by
  rw [sum_group_sources maps value, (maps_sources.map fun r => r.rawValue value).sum_eq]
  exact exact_decomposition value

theorem light_score_of_exact_rooted_polynomials (S : Example)
    [Nonempty S.V] [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (hFee : ∀ c, S.model.fee c = 1/10) (hRoot : ExactRootedPolynomialReconstruction) :
    (2184949338239110349:ℝ)/120000000000000000000 ≤ S.meanPentagonScore (1/10) := by
  exact light_score_of_checked_rows S hFee maps LocalRows.rows maps_checked maps_orbit
    light_mass_plans (raw_masks ▸ maps_sources.map RawHost.mask) LocalRows.rows_checked
    (exact_rooted_rows_actual_nonpositive_of_value S hRoot) exact_moment_split

theorem light_score_of_exact_rooted_reconstruction (S : Example)
    [Nonempty S.V] [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (hFee : ∀ c, S.model.fee c = 1/10) (hRoot : ExactRootedReconstruction) :
    (2184949338239110349:ℝ)/120000000000000000000 ≤ S.meanPentagonScore (1/10) :=
  light_score_of_checked_coefficients S hFee maps LocalRows.rows maps_checked maps_orbit
    light_mass_plans (raw_masks ▸ maps_sources.map RawHost.mask) LocalRows.rows_checked
    hRoot exact_moment_split

#print axioms light_score_of_exact_rooted_polynomials
#print axioms light_score_of_exact_rooted_reconstruction

end Jacobson.Certificate.LightPentagon.SourceRows
