import Jacobson.EffectiveSupportVarianceOrbit
import Jacobson.CertificateUniversalLowerSemantics
import Jacobson.CertificateUniversalVariance

/-! The universal variance objective on the actual finite-model samples. -/
namespace Jacobson.Certificate.UniversalVariance

open Orbits Sampling Local MeasureTheory Relabeling Projected
open scoped BigOperators

noncomputable local instance varianceClassType : Fintype HostClass := Fintype.ofFinite _

def varianceNumerator : ℤ := 3297

def varianceDenominator : ℤ := 1000000

def varianceMultiplier : ℤ :=
  8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215296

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
  decide

theorem objectiveRow_polynomial (mask : ℕ) (w : ℕ → ℝ) :
    polynomialValue w (rawHostPolynomial (objectiveRow mask)) =
      polynomialValue w (scalePolynomial varianceMultiplier
        (variancePolynomial varianceNumerator varianceDenominator)) :=
  polynomialValue_eq_of_matchesFast w (objective_match mask)

private theorem evaluate_scaled (value : MomentFunction) (mask : Nat) (c : Int) (p : SparsePolynomial) :
    evaluateHostPolynomial value mask (scalePolynomial c p) = (c:ℝ)*evaluateHostPolynomial value mask p := by
  induction p with
  | nil => simp [evaluateHostPolynomial,scalePolynomial]
  | cons a L ih =>
    obtain ⟨m,n⟩ := a
    simp only [evaluateHostPolynomial,scalePolynomial,List.map_cons,List.sum_cons,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

/-- The exact polynomial of the original certificate integrates to its
stated variance objective with the original integer scaling. -/
theorem actual_variance_objective {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    ((UniversalLower.hostCatalogue.masks.map fun m =>
      (objectiveRow m).rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure)))).sum =
      (objectiveScale:ℝ)*((3297:ℝ)/1000000-M.weightVariance) := by
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (m : ℕ) := evaluateHostPolynomial v m (variancePolynomial varianceNumerator varianceDenominator)
  have hEval (m : ℕ) : (objectiveRow m).rawValue v = (varianceMultiplier:ℝ)*f m := by
    rw [rawValue_eq_polynomial]
    exact (evaluate_classMoment_eq_of_eval _ _ _ (objectiveRow_polynomial m)).trans
      (evaluate_scaled v m _ _)
  change (UniversalLower.hostCatalogue.masks.map (fun m => (objectiveRow m).rawValue v)).sum = _
  simp only [hEval]
  rw [List.sum_map_mul_left, UniversalLower.hostCatalogue.sum_representatives]
  have h := class_variance_total M.sampler_feasible
    UniversalLower.hostCatalogue.representativeMask UniversalLower.hostCatalogue.rep_valid
    varianceNumerator varianceDenominator (by norm_num [varianceDenominator])
  change (∑ a, f (UniversalLower.hostCatalogue.representativeMask a)) = _ at h
  rw [h,varianceObjective_eq]
  have hIntegral : (∫ v : FeeSlot → V, EffectiveSupport.variance (M.sampler.weight (feeSeed v))
      ∂EffectiveSupport.Sampling.seedLaw M.seedMeasure FeeSlot) = M.weightVariance :=
    finite_sampler_variance M
  rw [hIntegral]
  norm_num only [varianceNumerator,varianceDenominator,varianceMultiplier,objectiveScale,
    Int.cast_ofNat]
  ring

#print axioms actual_variance_objective

end Jacobson.Certificate.UniversalVariance

