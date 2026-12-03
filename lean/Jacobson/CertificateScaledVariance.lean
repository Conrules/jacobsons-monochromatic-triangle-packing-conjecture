import Jacobson.EffectiveSupportVarianceOrbit
import Jacobson.CertificateUniversalLowerSemantics

/-! Apply a scaled variance objective written in the six-vertex coefficient basis. -/
namespace Jacobson.Certificate.Sampling

open Orbits Local MeasureTheory Relabeling Projected
open scoped BigOperators

noncomputable local instance varianceClassType : Fintype HostClass := Fintype.ofFinite _

theorem evaluate_scaled_polynomial (value : MomentFunction) (mask : Nat) (c : Int)
    (p : SparsePolynomial) :
    evaluateHostPolynomial value mask (scalePolynomial c p) =
      (c:ℝ) * evaluateHostPolynomial value mask p := by
  induction p with
  | nil => simp [evaluateHostPolynomial,scalePolynomial]
  | cons a L ih =>
    obtain ⟨m,n⟩ := a
    simp only [evaluateHostPolynomial,scalePolynomial,List.map_cons,List.sum_cons,Int.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem actual_scaled_variance_objective {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (num den multiplier : Int) (hden : 0 < den)
    (rows : Nat → RawHost) (mask_eq : ∀ mask, (rows mask).mask = mask)
    (coefficients : ∀ mask w, polynomialValue w (rawHostPolynomial (rows mask)) =
      polynomialValue w (scalePolynomial multiplier (variancePolynomial num den))) :
    ((UniversalLower.hostCatalogue.masks.map fun m =>
      (rows m).rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure)))).sum =
      (15 * (den:ℝ) * (multiplier:ℝ)) * ((num:ℝ)/(den:ℝ)-M.weightVariance) := by
  let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
  let f (m : ℕ) := evaluateHostPolynomial v m (variancePolynomial num den)
  have hEval (m : ℕ) : (rows m).rawValue v = (multiplier:ℝ)*f m := by
    rw [rawValue_eq_polynomial,mask_eq m]
    exact (evaluate_classMoment_eq_of_eval _ _ _ (coefficients m)).trans
      (evaluate_scaled_polynomial v m _ _)
  change (UniversalLower.hostCatalogue.masks.map (fun m => (rows m).rawValue v)).sum = _
  simp only [hEval]
  rw [List.sum_map_mul_left, UniversalLower.hostCatalogue.sum_representatives]
  have h := class_variance_total M.sampler_feasible
    UniversalLower.hostCatalogue.representativeMask UniversalLower.hostCatalogue.rep_valid
    num den (by exact_mod_cast hden.ne')
  change (∑ a, f (UniversalLower.hostCatalogue.representativeMask a)) = _ at h
  rw [h,varianceObjective_eq]
  have hIntegral : (∫ v : FeeSlot → V, EffectiveSupport.variance (M.sampler.weight (feeSeed v))
      ∂EffectiveSupport.Sampling.seedLaw M.seedMeasure FeeSlot) = M.weightVariance :=
    finite_sampler_variance M
  rw [hIntegral]
  ring

end Jacobson.Certificate.Sampling
