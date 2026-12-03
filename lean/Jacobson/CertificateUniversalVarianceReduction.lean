import Jacobson.CertificateUniversalVarianceObjective
import Jacobson.CertificateUniversalVarianceFeePolynomial
import Jacobson.CertificateConsequences
import Jacobson.CertificateModelFeasible
import Jacobson.CertificateWeightedProjectedData

/-! Reduction of the numerical upper-variance certificate on a single
finite model. The unverified obligations are the coefficient expansion and
the sign of the remaining local and rooted terms. -/
namespace Jacobson.Certificate.UniversalVariance

open Orbits Local Sampling Relabeling MeasureTheory SourceRows

/-- The original integer objective and signed fee correction use the same
moment table. It suffices to check the stated coefficient expansion and
the remaining constraint contribution on that table. -/
theorem variance_lt_of_actual_expansion {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFees : ∀ c, M.fee c = 1/10)
    (rowMaps : List GroupMap) (hGroups : rowMaps.map GroupMap.orbit = groups)
    (hMasks : rowMaps.map GroupMap.mask = UniversalLower.maps.map GroupMap.mask)
    (constraintValue : ℝ) (hConstraint : constraintValue ≤ 0)
    (hExpansion :
      let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
      evaluateGroups groups (groupMass rowMaps moments) (groupMoment rowMaps moments) =
        (UniversalLower.hostCatalogue.masks.map (fun m => (objectiveRow m).rawValue moments)).sum +
        (UniversalLower.hostCatalogue.masks.map (fun m =>
          evaluateHostPolynomial moments m
            (Cost.hostPolynomial Cost.UniversalLower.table feeCoeff 1 10 m))).sum +
        ProjectedWeights.weightedSum moments ProjectedWeights.UniversalVariance.assignments +
        constraintValue) :
    M.weightVariance < (3297:ℝ)/1000000 := by
  let moments := coordinateMoment (classMoment M.sampler M.seedMeasure)
  have hBox := UniversalLower.actual_box M.sampler M.seedMeasure
  have hMass : 0 < sumMass groups (groupMass rowMaps moments) := by
    rw [← hGroups,sumMass_eq]
    change 0 < (rowMaps.map (fun r => moments ⟨r.mask, []⟩)).sum
    have hSame :
        (rowMaps.map (fun r => moments ⟨r.mask, []⟩)).sum =
          (UniversalLower.maps.map (fun r => moments ⟨r.mask, []⟩)).sum := by
      change (rowMaps.map ((fun m => moments ⟨m, []⟩) ∘ GroupMap.mask)).sum =
        (UniversalLower.maps.map ((fun m => moments ⟨m, []⟩) ∘ GroupMap.mask)).sum
      rw [← List.map_map, hMasks, List.map_map]
    rw [hSame]
    exact UniversalLower.group_positive M.sampler_feasible
  have feasible := M.sampler_feasible
  have hSupport := classMoment_supportsFeasible M.sampler M.seedMeasure
    (model_mask_feasible feasible) (model_mask_feasible (Cost.UniversalLower.swap_feasible feasible))
  have hProjected := ProjectedWeights.UniversalVariance.nonpositive moments hSupport
  let projectedValue := ProjectedWeights.weightedSum moments ProjectedWeights.UniversalVariance.assignments
  have hObjective := actual_variance_objective M
  have hFeeRows := actual_fee_polynomial_zero M hFees
  dsimp only at hExpansion
  rw [hObjective,hFeeRows,add_zero] at hExpansion
  refine variance_lt_of_expansion
    (groupMass rowMaps moments) (groupMoment rowMaps moments) M.weightVariance
    (projectedValue + constraintValue)
    (groupMass_nonnegative rowMaps moments hBox) (groupMoment_box rowMaps moments hBox)
    hMass ?_ (add_nonpos hProjected hConstraint)
  simpa only [add_assoc] using hExpansion

#print axioms variance_lt_of_actual_expansion

end Jacobson.Certificate.UniversalVariance
