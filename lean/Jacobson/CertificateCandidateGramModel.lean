import Jacobson.CertificateRootedBlockSemantics
import Jacobson.CertificateRootedSourceValues

namespace Jacobson.Certificate.RootNumerics

open Flags Orbits Local Sampling MeasureTheory Relabeling

/-- Realize the entire list of 720 numerical pose terms with the same
certified lookups, for every host mask and every edge weighting. -/
theorem candidate_pose_value (lookup : List FamilyLookup) (data : List RootNumerics.Family)
    (entry : Entry) (hd : data = lookup.map (fun f => f.family.numerics))
    (he : ∀ g f, lookup[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (mask : Nat) (w : Nat → ℝ) :
    polynomialValue w (poseEdges.flatMap (atPose data entry mask)) =
      polynomialValue w (rootedHostPolynomial (lookup.map FamilyLookup.family) mask) := by
  refine (RootNumerics.polynomialValue_flatMap w _ _).trans
    (Eq.trans (congrArg List.sum ?_) (rootedWithEdges_value lookup mask w))
  exact List.map_congr_left (fun p _ =>
    congrArg (polynomialValue w) (numerics_atPose_eq lookup data entry hd he mask p))

theorem checked_rows_of_pose_values (lookup : List FamilyLookup) (data : List RootNumerics.Family)
    (entry : Entry) (hd : data = lookup.map (fun f => f.family.numerics))
    (he : ∀ g f, lookup[g]? = some f →
      ∀ i j : Fin f.family.dimension, entry g i.val j.val = f.entry i j)
    (rows : List RawHost) (h : ∀ r ∈ rows, ∀ w,
      polynomialValue w (rawHostPolynomial r) =
        polynomialValue w (poseEdges.flatMap (atPose data entry r.mask))) :
    CheckedRootRows (lookup.map FamilyLookup.family) rows := by
  induction rows with
  | nil => exact .nil
  | cons r tail ih =>
    apply CheckedRootRows.cons (fun w => (h r List.mem_cons_self w).trans
      (candidate_pose_value lookup data entry hd he r.mask w))
    exact ih (fun t ht => h t (List.mem_cons_of_mem r ht))

theorem candidate_integral_nonpositive {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (M : FiniteModel V) (fs : List Flags.Family)
    (valid : ∀ f ∈ fs, f.factor.usesRootOnly f.scheme.size ∧ FactorSound f.scheme f.rootMask f.factor ∧
      ∀ v, 0 ≤ PackedGram.matrixValue f.dimension f.values.toList v) :
    (∫ u : Slot → V, rootedTest M.sampler fs u ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0 := by
  simp_rw [rootedTest_weight M.sampler fs _ (fun f hf => (valid f hf).1)]
  exact rootedPolynomial_finite_integral_nonpositive M fs valid

end Jacobson.Certificate.RootNumerics
