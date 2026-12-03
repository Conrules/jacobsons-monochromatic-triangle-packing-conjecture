import Jacobson.CertificateScaledVariance
import Jacobson.CertificateStationarity

namespace Jacobson.Certificate.Stationarity

open Orbits Sampling Local MeasureTheory Relabeling Projected

def varianceNumerator : ℤ := 219
def varianceDenominator : ℤ := 125000
def varianceMultiplier : ℤ := 22713710134237715329666368996500141698551292521478689383796568724394977753543685103943470334805111423773828800195818060422956300894208

def objectiveCoefficient : Monomial → ℤ
  | [] => varianceMultiplier * (15 * varianceNumerator)
  | [_] => -(varianceMultiplier * varianceDenominator)
  | [a,b] => if a=b then varianceMultiplier * varianceDenominator else 0
  | _ => 0

def objectiveRow (mask : ℕ) : RawHost :=
  ⟨mask, false, quadraticMonomials.map objectiveCoefficient⟩

private theorem objective_match (mask : ℕ) :
    matchesFast (rawHostPolynomial (objectiveRow mask))
      (scalePolynomial varianceMultiplier (variancePolynomial varianceNumerator varianceDenominator)) = true := by
  change matchesFast (rawHostPolynomial (objectiveRow 0))
    (scalePolynomial varianceMultiplier (variancePolynomial varianceNumerator varianceDenominator)) = true
  decide +kernel

theorem objectiveRow_polynomial (mask : ℕ) (w : ℕ → ℝ) :
    polynomialValue w (rawHostPolynomial (objectiveRow mask)) =
      polynomialValue w (scalePolynomial varianceMultiplier
        (variancePolynomial varianceNumerator varianceDenominator)) :=
  polynomialValue_eq_of_matchesFast w (objective_match mask)

/-- The stationarity source objective is the mean variance defect with
its exact integer normalization. -/
theorem actual_variance_objective {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    ((UniversalLower.hostCatalogue.masks.map fun m =>
      (objectiveRow m).rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure)))).sum =
      (objectiveScale:ℝ)*((219:ℝ)/125000-M.weightVariance) := by
  have h := actual_scaled_variance_objective M varianceNumerator varianceDenominator
    varianceMultiplier (by decide) objectiveRow (fun _ => rfl) objectiveRow_polynomial
  norm_num [varianceNumerator,varianceDenominator,varianceMultiplier,objectiveScale] at *
  exact h

#print axioms actual_variance_objective

end Jacobson.Certificate.Stationarity
