import Jacobson.CertificateFlagOrientedIntegral
import Jacobson.CertificateHostCatalogue
import Jacobson.EffectiveSupportFiniteOrientation

/-! Transport a complete family of rooted weight polynomials to the
symmetrized moment table of one finite cover. -/
namespace Jacobson.Certificate.Sampling

open Flags Local Orbits Relabeling MeasureTheory
open scoped BigOperators

private theorem rootedBlock_classIntegral_of_value
    {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (families : List Family)
    (rootOnly : ∀ family ∈ families, family.factor.usesRootOnly family.scheme.size)
    (host : RawHost)
    (same : ∀ w : Nat → Real, polynomialValue w (rawHostPolynomial host) =
      polynomialValue w (rootedHostPolynomial families host.mask)) :
    host.rawValue (coordinateMoment (classMoment K μ)) =
      (orbitCard (graphOfMask host.mask) : ℝ) *
        ((∑ g : SixPermutations, scoreIntegral K μ (graphOfMask host.mask)
          (fun u => rootedTest K families (permuteDraw g u))) +
         (∑ g : SixPermutations, scoreIntegral K.swap μ (graphOfMask host.mask)
          (fun u => rootedTest K.swap families (permuteDraw g u)))) / 2 := by
  rw [rawValue_eq_polynomial, evaluate_classMoment]
  simp_rw [same]
  rw [rootedHostPolynomial_integral feasible families rootOnly host.mask,
    rootedHostPolynomial_integral (Cost.UniversalLower.swap_feasible feasible)
      families rootOnly host.mask]
  ring

noncomputable local instance rootedClassType : Fintype HostClass := Fintype.ofFinite _

/-- Once the coefficient identities are known, the raw host sum has the
sign of the rooted test in each of the original and exchanged colorings. -/
theorem rootedBlocks_actual_nonpositive_of_integrals {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) (catalogue : CompleteHostCatalogue)
    (blocks : List RawHost) (families : List Family)
    (hMasks : blocks.map RawHost.mask = catalogue.masks)
    (rootOnly : ∀ family ∈ families, family.factor.usesRootOnly family.scheme.size)
    (hValues : ∀ host ∈ blocks, ∀ w : Nat → ℝ,
      polynomialValue w (rawHostPolynomial host) =
        polynomialValue w (rootedHostPolynomial families host.mask))
    (hSign : (∫ u : Slot → V, rootedTest M.sampler families u
      ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0)
    (hSwapSign : (∫ u : Slot → V, rootedTest M.sampler.swap families u
      ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0) :
    (blocks.map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))).sum ≤ 0 := by
  let f (mask : Nat) : ℝ :=
    (orbitCard (graphOfMask mask) : ℝ) *
      ((∑ g : SixPermutations, scoreIntegral M.sampler M.seedMeasure (graphOfMask mask)
        (fun u => rootedTest M.sampler families (permuteDraw g u))) +
       (∑ g : SixPermutations, scoreIntegral M.sampler.swap M.seedMeasure (graphOfMask mask)
        (fun u => rootedTest M.sampler.swap families (permuteDraw g u)))) / 2
  have hexact : (blocks.map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))) =
      blocks.map (fun host => f host.mask) :=
    List.map_congr_left (fun host hhost =>
      rootedBlock_classIntegral_of_value M.sampler_feasible families rootOnly host (hValues host hhost))
  rw [hexact]
  change (blocks.map (f ∘ RawHost.mask)).sum ≤ 0
  rw [← List.map_map, hMasks, catalogue.sum_representatives]
  unfold f
  simp only [mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [relabelled_score_sum M.sampler_feasible _ catalogue.rep_valid _ .of_finite,
      relabelled_score_sum (Cost.UniversalLower.swap_feasible M.sampler_feasible)
        _ catalogue.rep_valid _ .of_finite]
  refine div_nonpos_of_nonpos_of_nonneg (add_nonpos ?_ ?_) (by norm_num : (0:Real) ≤ 2)
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hSign
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hSwapSign

private theorem rootedTest_finite_integral_sign {V : Type} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) (families : List Family)
    (valid : ∀ family ∈ families, family.factor.usesRootOnly family.scheme.size ∧
      FactorSound family.scheme family.rootMask family.factor ∧
      ∀ vector, 0 ≤ PackedGram.matrixValue family.dimension family.values.toList vector) :
    (∫ u : Slot → V, rootedTest M.sampler families u
      ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0 := by
  simp_rw [rootedTest_weight M.sampler families _
    (fun family hf => (valid family hf).1)]
  exact rootedPolynomial_finite_integral_nonpositive M families valid

/-- Independent attachments realize the positive semidefinite root family
tests, which forces the reconstructed raw host sum to be nonpositive. -/
theorem rootedBlocks_actual_nonpositive_of_psd {V : Type} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) (catalogue : CompleteHostCatalogue)
    (blocks : List RawHost) (families : List Family)
    (hMasks : blocks.map RawHost.mask = catalogue.masks)
    (valid : ∀ family ∈ families, family.factor.usesRootOnly family.scheme.size ∧
      FactorSound family.scheme family.rootMask family.factor ∧
      ∀ vector, 0 ≤ PackedGram.matrixValue family.dimension family.values.toList vector)
    (hValues : ∀ host ∈ blocks, ∀ w : Nat → ℝ,
      polynomialValue w (rawHostPolynomial host) =
        polynomialValue w (rootedHostPolynomial families host.mask)) :
    (blocks.map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))).sum ≤ 0 := by
  have hSwap : M.swapColors.sampler = M.sampler.swap := by
    unfold FiniteModel.sampler DecoratedSampler.swap
    congr 1
    funext p
    cases h : M.color p.1 p.2.1 <;>
      simp [FiniteModel.swapColors, FiniteModel.asBool, FiniteModel.other, h]
  have hs := rootedTest_finite_integral_sign M.swapColors families valid
  rw [hSwap] at hs
  exact rootedBlocks_actual_nonpositive_of_integrals M catalogue blocks families hMasks
    (fun family hf => (valid family hf).1) hValues
      (rootedTest_finite_integral_sign M families valid) hs

#print axioms rootedBlocks_actual_nonpositive_of_psd

end Jacobson.Certificate.Sampling
