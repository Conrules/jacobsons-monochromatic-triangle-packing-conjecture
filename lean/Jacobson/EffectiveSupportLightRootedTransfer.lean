import Jacobson.CertificateLightPentagonRooted
import Jacobson.CertificateFlagOrientedIntegral
import Jacobson.EffectiveSupportPentagonOrbit
import Jacobson.CertificateHostCatalogue

/-! Transfer the light certificate's rooted terms to its independently
sampled sign proof. The remaining input compares exact integer polynomials. -/
namespace Jacobson.Certificate.LightPentagon

open Flags Orbits Local Sampling Relabeling MeasureTheory
open Jacobson.MomentLimit Jacobson.EffectiveSupport.Sampling
open scoped BigOperators

noncomputable local instance lightRootClasses : Fintype HostClass := Fintype.ofFinite _

def RootedCoefficientsMatch (rows : List RawHost) : Prop :=
  ∀ host ∈ rows,
    matchesFast (rawHostPolynomial host) (rootedHostPolynomialCompact rootedFamilies host.mask) = true

def checkRootedCoefficients (rows : List RawHost) : Bool :=
  rows.all (fun host =>
    matchesFast (rawHostPolynomial host) (rootedHostPolynomialCompact rootedFamilies host.mask))

theorem checkRootedCoefficients_sound {rows : List RawHost} (h : checkRootedCoefficients rows = true) :
    RootedCoefficientsMatch rows :=
  List.all_eq_true.mp h

private theorem block_integral {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (feasible : FeasibleDecoratedModel μ q K.color K.weight) (host : RawHost)
    (matched : matchesFast (rawHostPolynomial host)
      (rootedHostPolynomialCompact rootedFamilies host.mask) = true) :
    scoreIntegral K μ (graphOfMask host.mask)
      (fun u => polynomialValue (coordinateWeight K u) (rawHostPolynomial host)) =
      ∑ g : SixPermutations, scoreIntegral K μ (graphOfMask host.mask)
        (fun u => rootedTest K rootedFamilies (permuteDraw g u)) := by
  have h (u : Slot → Ω) :
      polynomialValue (coordinateWeight K u) (rawHostPolynomial host) =
      polynomialValue (coordinateWeight K u) (rootedHostPolynomial rootedFamilies host.mask) :=
    (polynomialValue_eq_of_matchesFast _ matched).trans
      (rootedHostPolynomialCompact_value _ _ _)
  simp_rw [h]
  exact rootedHostPolynomial_integral feasible rootedFamilies
    (fun family hf => (rootedFamilies_valid family hf).1) host.mask

private theorem finiteRooted_nonpos (S : Example) [Nonempty S.V] [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] :
    (∫ u : Slot → S.V, rootedTest S.model.sampler rootedFamilies u
      ∂(Measure.pi fun _ : Slot => S.model.seedMeasure)) ≤ 0 := by
  simp_rw [rootedTest_weight S.model.sampler rootedFamilies _
    (fun family hf => (rootedFamilies_valid family hf).1)]
  exact actual_rooted_integral_nonpositive S.model

theorem rootedRows_actual_nonpositive (S : Example) [Nonempty S.V] [MeasurableSpace S.V]
    [MeasurableSingletonClass S.V] (C : CompleteHostCatalogue) (rows : List RawHost)
    (masks : rows.map RawHost.mask = C.masks)
    (matched : RootedCoefficientsMatch rows) :
    (rows.map fun host => host.rawValue
      (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure))).sum ≤ 0 := by
  let K := S.model.sampler
  let μ := S.model.seedMeasure
  let f (m : ℕ) : ℝ :=
    (orbitCard (graphOfMask m):ℝ) *
      ((∑ g : SixPermutations, scoreIntegral K μ (graphOfMask m)
        (fun u => rootedTest K rootedFamilies (permuteDraw g u))) +
       (∑ g : SixPermutations, scoreIntegral K.swap μ (graphOfMask m)
        (fun u => rootedTest K.swap rootedFamilies (permuteDraw g u)))) / 2
  have hK := S.model.sampler_feasible
  have hS := Cost.UniversalLower.swap_feasible hK
  have he (host : RawHost) (hh : host ∈ rows) :
      host.rawValue (coordinateMoment (classMoment K μ)) = f host.mask := by
    rw [rawValue_eq_polynomial, evaluate_classMoment,
      block_integral hK host (matched host hh), block_integral hS host (matched host hh)]
    unfold f
    ring
  change (rows.map (fun host => host.rawValue (coordinateMoment (classMoment K μ)))).sum ≤ 0
  rw [List.map_congr_left he]
  change (rows.map (f ∘ RawHost.mask)).sum ≤ 0
  rw [← List.map_map, masks, C.sum_representatives]
  unfold f
  simp only [mul_add]
  rw [← Finset.sum_div, Finset.sum_add_distrib,
      relabelled_score_sum hK _ C.rep_valid _ .of_finite,
      relabelled_score_sum hS _ C.rep_valid _ .of_finite]
  have hSwap := finiteRooted_nonpos (swappedExample S)
  change (∫ u, rootedTest (swappedExample S).model.sampler rootedFamilies u
    ∂(Measure.pi fun _ : Slot => μ)) ≤ 0 at hSwap
  rw [sampler_swap S] at hSwap
  exact div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (finiteRooted_nonpos S))
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hSwap)) (by norm_num)

#print axioms rootedRows_actual_nonpositive

end Jacobson.Certificate.LightPentagon
