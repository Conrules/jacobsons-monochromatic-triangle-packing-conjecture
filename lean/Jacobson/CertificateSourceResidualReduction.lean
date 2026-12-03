import Jacobson.CertificateTwoVarianceReduction
import Jacobson.CertificateUniversalVarianceRootAllowance
import Jacobson.CertificateStationarityRootBudget
import Jacobson.CertificateStationarityDegreeSemantics

namespace Jacobson.Certificate.Stationarity

open Orbits Local Sampling Relabeling MeasureTheory MomentLimit StationaryDegree

noncomputable def objectiveAndConditions {V : Type} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) : ℝ :=
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  (UniversalLower.hostCatalogue.masks.map fun m => (objectiveRow m).rawValue v).sum +
    (SourceRows.conditionRows.toList.map fun row => row.rawValue v).sum

noncomputable def rootedSum {V : Type} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) : ℝ :=
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  (SourceRows.rootedRows.toList.map fun row => row.rawValue v).sum

theorem variance_of_original_residuals (E : Example) [MeasurableSpace E.V]
    [MeasurableSingletonClass E.V] (exactDegree : Degree.ExactRows)
    (degrees : ∀ x, 0 < E.model.vertexMass x →
      CertificateRows (E.model.rowFee .red x) (E.model.rowFee .blue x))
    (positive : 0 < objectiveAndConditions E.model + rootedSum E.model)
    (allowance : rootedSum E.model ≤ (objectiveScale : ℝ) * (7/1000000 : ℝ)) :
    E.model.weightVariance < (176 : ℝ)/100000 := by
  apply variance_lt_of_root_budget E (Degree.degreeRows_actual_nonpositive E exactDegree degrees)
  exact positive.trans_le (add_le_add le_rfl allowance)

end Jacobson.Certificate.Stationarity

namespace Jacobson.Manuscript

open Certificate Certificate.Orbits Certificate.Sampling Certificate.Relabeling
open MomentLimit StationaryDegree MeasureTheory

abbrev UniversalRootAllowance : Prop :=
  ∀ (E : Example) [Nonempty E.V] [MeasurableSpace E.V] [MeasurableSingletonClass E.V],
      (∀ c, E.model.fee c = 1/10) →
      let v := coordinateMoment (classMoment E.model.sampler E.model.seedMeasure)
      (UniversalVariance.rootedRows.map fun r => r.rawValue v).sum ≤
        (UniversalVariance.objectiveScale : ℝ)*(31/50000 : ℝ)

abbrev StationaryRootAllowance : Prop :=
  ∀ (E : Example) [Nonempty E.V] [MeasurableSpace E.V] [MeasurableSingletonClass E.V],
      (∀ c, E.model.fee c = 1/10) →
      Certificate.Stationarity.rootedSum E.model ≤ (Certificate.Stationarity.objectiveScale : ℝ)*(7/1000000 : ℝ)

abbrev StationaryResidualPositive : Prop :=
  ∀ (E : Example) [Nonempty E.V] [MeasurableSpace E.V] [MeasurableSingletonClass E.V],
      (∀ c, E.model.fee c = 1/10) →
      0 < Certificate.Stationarity.objectiveAndConditions E.model + Certificate.Stationarity.rootedSum E.model

/-- Both rooted inequalities and the signed stationary expansion refer to
the same finite model passed by the sharp packing reduction. -/
theorem asymptotic_of_source_residuals (exactDegree : Certificate.Stationarity.Degree.ExactRows)
    (u : UniversalRootAllowance) (s : StationaryRootAllowance) (expansion : StationaryResidualPositive) :
    JacobsonAsymptotic := by
  apply asymptotic_of_two_variance_bounds
  · intro E fees
    letI : MeasurableSpace E.V := ⊤
    letI : MeasurableSingletonClass E.V := ⟨fun _ => trivial⟩
    haveI : Nonempty E.V := by
      by_contra hn
      letI : IsEmpty E.V := not_nonempty_iff.mp hn
      have h := E.model.vertexMass_total
      simp at h
    exact (UniversalVariance.variance_lt_universal_target_of_allowance E.model fees (by
      simpa only [show (62/100000 : ℝ) = 31/50000 by norm_num] using u E fees)).le
  · intro E fees deg
    letI : MeasurableSpace E.V := ⊤
    letI : MeasurableSingletonClass E.V := ⟨fun _ => trivial⟩
    haveI : Nonempty E.V := by
      by_contra hn
      letI : IsEmpty E.V := not_nonempty_iff.mp hn
      have h := E.model.vertexMass_total
      simp at h
    exact (Certificate.Stationarity.variance_of_original_residuals E exactDegree deg
      (expansion E fees) (s E fees)).le

#print axioms asymptotic_of_source_residuals

end Jacobson.Manuscript
