import Jacobson.CertificateCandidateGramModel
import Jacobson.CertificateLabelledScore

namespace Jacobson.Certificate.RootNumerics

open Flags Local Sampling Relabeling MeasureTheory

/-- The concrete numerical pose expression already has a nonpositive total
on one model, before any comparison to a frozen row of coefficients. -/
theorem candidate_catalogue_nonpositive {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (C : CompleteHostCatalogue)
    (lookup : List FamilyLookup) (data : List RootNumerics.Family) (entry : Entry)
    (hd : data = lookup.map (fun f => f.family.numerics))
    (he : ∀ g f, lookup[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (valid : ∀ f ∈ lookup.map FamilyLookup.family,
      f.factor.usesRootOnly f.scheme.size ∧ FactorSound f.scheme f.rootMask f.factor ∧
      ∀ v, 0 ≤ PackedGram.matrixValue f.dimension f.values.toList v) :
    let v := coordinateMoment (classMoment M.sampler M.seedMeasure)
    (C.masks.map fun m => evaluateHostPolynomial v m (poseEdges.flatMap (atPose data entry m))).sum ≤ 0 := by
  let fs := lookup.map FamilyLookup.family
  let coordinates := coordinateMoment (classMoment M.sampler M.seedMeasure)
  have legal : LegalLabelledPolynomial (rootedPolynomial fs) := fun m =>
    rootedPolynomial_edges fs m (fun f hf => (valid f hf).1)
  have poses (m : Nat) :
      evaluateHostPolynomial coordinates m (poseEdges.flatMap (atPose data entry m)) =
      evaluateHostPolynomial coordinates m (labelledHostPolynomial (rootedPolynomial fs) m) :=
    evaluate_classMoment_eq_of_eval m _ _ (candidate_pose_value lookup data entry hd he m)
  have exchange : M.swapColors.sampler = M.sampler.swap := by
    unfold FiniteModel.sampler DecoratedSampler.swap
    congr 1
    funext p
    cases h : M.color p.1 p.2.1 <;>
      simp [FiniteModel.swapColors, FiniteModel.asBool, FiniteModel.other, h]
  have first := candidate_integral_nonpositive M fs valid
  have second := candidate_integral_nonpositive M.swapColors fs valid
  rw [exchange] at second
  change (C.masks.map fun m => evaluateHostPolynomial coordinates m
    (poseEdges.flatMap (atPose data entry m))).sum ≤ 0
  rw [show (C.masks.map fun m => evaluateHostPolynomial coordinates m
          (poseEdges.flatMap (atPose data entry m))) =
        C.masks.map (fun m => evaluateHostPolynomial coordinates m
          (labelledHostPolynomial (rootedPolynomial fs) m)) from
      List.map_congr_left (fun m _ => poses m)]
  rw [labelledHostPolynomial_finite_sum M C _ legal]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (add_nonpos first second)

#print axioms candidate_catalogue_nonpositive

end Jacobson.Certificate.RootNumerics
