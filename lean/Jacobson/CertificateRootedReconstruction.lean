import Jacobson.CertificateFlagOrientedIntegral
import Jacobson.CertificateUniversalLowerRooted
import Jacobson.CertificateUniversalLowerComponents
import Jacobson.CertificateUniversalLowerSemantics
import Jacobson.EffectiveSupportFiniteOrientation

namespace Jacobson.Certificate.UniversalLower

open Flags Local Orbits Relabeling Sampling MeasureTheory
open scoped BigOperators

/-- The finite coefficient identity connecting the rooted rank-one source
rows to the raw six-host blocks. It does not quantify over any graph model. -/
def RootedCoefficientsMatch : Prop :=
  ∀ host ∈ rootedBlocks.take 156,
    matchesFast (rawHostPolynomial host) (rootedHostPolynomialCompact rootedFamilies host.mask) = true

def checkRootedCoefficients : Bool :=
  (rootedBlocks.take 156).all (fun host =>
    matchesFast (rawHostPolynomial host) (rootedHostPolynomialCompact rootedFamilies host.mask))

theorem checkRootedCoefficients_sound (h : checkRootedCoefficients = true) : RootedCoefficientsMatch :=
  List.all_eq_true.mp h

/-- The blockwise identity needed by integration. This form also permits
a checker that changes the way integer coefficients are accumulated. -/
def RootedValuesMatch : Prop :=
  ∀ host ∈ rootedBlocks.take 156, ∀ weight : Nat → Real,
    polynomialValue weight (rawHostPolynomial host) =
      polynomialValue weight (rootedHostPolynomial rootedFamilies host.mask)

theorem RootedCoefficientsMatch.valuesMatch (h : RootedCoefficientsMatch) : RootedValuesMatch := by
  intro host present weight
  exact (polynomialValue_eq_of_matchesFast weight (h host present)).trans
    (rootedHostPolynomialCompact_value _ _ _)

theorem rootedBlock_integral_of_values {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Real}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (reconstructed : RootedValuesMatch) (host : RawHost)
    (present : host ∈ rootedBlocks.take 156) :
    scoreIntegral K μ (graphOfMask host.mask)
      (fun u => polynomialValue (coordinateWeight K u) (rawHostPolynomial host)) =
      ∑ g : SixPermutations, scoreIntegral K μ (graphOfMask host.mask)
        (fun u => rootedTest K rootedFamilies (permuteDraw g u)) := by
  have hexact (u : Sampling.Slot → Ω) :
      polynomialValue (coordinateWeight K u) (rawHostPolynomial host) =
        polynomialValue (coordinateWeight K u) (rootedHostPolynomial rootedFamilies host.mask) :=
    reconstructed host present _
  simp_rw [hexact]
  exact rootedHostPolynomial_integral feasible rootedFamilies
    (fun family hf => (rootedFamilies_valid family hf).1) host.mask

theorem rootedBlock_classIntegral_of_values {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Real}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (reconstructed : RootedValuesMatch) (host : RawHost)
    (present : host ∈ rootedBlocks.take 156) :
    host.rawValue (coordinateMoment (classMoment K μ)) =
      (orbitCard (graphOfMask host.mask) : Real) *
        ((∑ g : SixPermutations, scoreIntegral K μ (graphOfMask host.mask)
          (fun u => rootedTest K rootedFamilies (permuteDraw g u))) +
         (∑ g : SixPermutations, scoreIntegral K.swap μ (graphOfMask host.mask)
          (fun u => rootedTest K.swap rootedFamilies (permuteDraw g u)))) / 2 := by
  rw [rawValue_eq_polynomial, evaluate_classMoment,
    rootedBlock_integral_of_values feasible reconstructed host present,
    rootedBlock_integral_of_values (Cost.UniversalLower.swap_feasible feasible) reconstructed host present]
  ring

theorem rootedBlock_integral {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Real}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (reconstructed : RootedCoefficientsMatch) (host : RawHost)
    (present : host ∈ rootedBlocks.take 156) :
    scoreIntegral K μ (graphOfMask host.mask)
      (fun u => polynomialValue (coordinateWeight K u) (rawHostPolynomial host)) =
      ∑ g : SixPermutations, scoreIntegral K μ (graphOfMask host.mask)
        (fun u => rootedTest K rootedFamilies (permuteDraw g u)) :=
  rootedBlock_integral_of_values feasible reconstructed.valuesMatch host present

theorem rootedBlock_classIntegral {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : Real}
    (feasible : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (reconstructed : RootedCoefficientsMatch) (host : RawHost)
    (present : host ∈ rootedBlocks.take 156) :
    host.rawValue (coordinateMoment (classMoment K μ)) =
      (orbitCard (graphOfMask host.mask) : Real) *
        ((∑ g : SixPermutations, scoreIntegral K μ (graphOfMask host.mask)
          (fun u => rootedTest K rootedFamilies (permuteDraw g u))) +
         (∑ g : SixPermutations, scoreIntegral K.swap μ (graphOfMask host.mask)
          (fun u => rootedTest K.swap rootedFamilies (permuteDraw g u)))) / 2 :=
  rootedBlock_classIntegral_of_values feasible reconstructed.valuesMatch host present

theorem rootedTest_finite_integral_nonpositive {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    (∫ u : Slot → V, rootedTest M.sampler rootedFamilies u
      ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0 := by
  simp_rw [rootedTest_weight M.sampler rootedFamilies _
    (fun family hf => (rootedFamilies_valid family hf).1)]
  exact actual_rooted_integral_nonpositive M

theorem rootedTest_finite_swap_integral_nonpositive {V : Type} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V) :
    (∫ u : Slot → V, rootedTest M.sampler.swap rootedFamilies u
      ∂(Measure.pi fun _ : Slot => M.seedMeasure)) ≤ 0 := by
  have hs : M.swapColors.sampler = M.sampler.swap := by
    unfold FiniteModel.sampler DecoratedSampler.swap
    congr 1
    funext p
    cases h : M.color p.1 p.2.1 <;>
      simp [FiniteModel.swapColors, FiniteModel.asBool, FiniteModel.other, h]
  have h := rootedTest_finite_integral_nonpositive M.swapColors
  rw [hs] at h
  exact h

noncomputable local instance classType : Fintype HostClass := Fintype.ofFinite _

private theorem rootMasks : (rootedBlocks.take 156).map RawHost.mask = hostCatalogue.masks := by
  rfl

theorem rootedBlocks_actual_nonpositive_of_values (reconstructed : RootedValuesMatch)
    {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) :
    (rootedBlocks.map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))).sum ≤ 0 := by
  conv_lhs => rw [← List.take_append_drop 156 rootedBlocks]
  rw [List.map_append, List.sum_append]
  have hz : ((rootedBlocks.drop 156).map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨host, hh, rfl⟩ := List.mem_map.mp hx
    exact rootedBlocks_cubic_zero _ host hh
  rw [hz, add_zero]
  let f (mask : Nat) : Real :=
    (orbitCard (graphOfMask mask) : Real) *
      ((∑ g : SixPermutations, scoreIntegral M.sampler M.seedMeasure (graphOfMask mask)
        (fun u => rootedTest M.sampler rootedFamilies (permuteDraw g u))) +
       (∑ g : SixPermutations, scoreIntegral M.sampler.swap M.seedMeasure (graphOfMask mask)
        (fun u => rootedTest M.sampler.swap rootedFamilies (permuteDraw g u)))) / 2
  have he : ((rootedBlocks.take 156).map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))) =
      (rootedBlocks.take 156).map (fun host => f host.mask) :=
    List.map_congr_left (fun host hh =>
      rootedBlock_classIntegral_of_values M.sampler_feasible reconstructed host hh)
  rw [he]
  change ((rootedBlocks.take 156).map (f ∘ RawHost.mask)).sum ≤ 0
  rw [← List.map_map, rootMasks, hostCatalogue.sum_representatives]
  unfold f
  simp only [mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  rw [relabelled_score_sum M.sampler_feasible _ hostCatalogue.rep_valid _ .of_finite,
      relabelled_score_sum (Cost.UniversalLower.swap_feasible M.sampler_feasible)
        _ hostCatalogue.rep_valid _ .of_finite]
  refine div_nonpos_of_nonpos_of_nonneg (add_nonpos ?_ ?_) (by norm_num : (0:Real) ≤ 2)
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (rootedTest_finite_integral_nonpositive M)
  · exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (rootedTest_finite_swap_integral_nonpositive M)

theorem rootedBlocks_actual_nonpositive (reconstructed : RootedCoefficientsMatch)
    {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (M : FiniteModel V) :
    (rootedBlocks.map fun host =>
      host.rawValue (coordinateMoment (classMoment M.sampler M.seedMeasure))).sum ≤ 0 :=
  rootedBlocks_actual_nonpositive_of_values reconstructed.valuesMatch M

end Jacobson.Certificate.UniversalLower
