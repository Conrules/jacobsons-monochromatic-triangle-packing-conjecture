
import Jacobson.CertificateHostCatalogue
import Jacobson.CertificateUniversalLowerCatalog
import Jacobson.CertificateUniversalLowerComponents

/-! Transport the exact arithmetic catalogue and fee polynomials to the
moment table of an actual finite model. -/
namespace Jacobson.Certificate.UniversalLower

open Relabeling Sampling Orbits Local MeasureTheory
open scoped BigOperators

noncomputable def hostCatalogue : CompleteHostCatalogue where
  masks := Catalog.representativeMasks
  nodup := Catalog.signatures_distinct.of_map _
  covers := Catalog.masks_cover
  noRepeated := Catalog.no_repeated_classes

theorem group_positive {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight) :
    0 < (maps.map fun g => g.mass (coordinateMoment (classMoment K μ))).sum := by
  apply classMoment_mass_pos h maps (fun g => graphOfMask g.mask)
  intro a
  obtain ⟨n,hn,he⟩ := graphOfMask_surjective a
  obtain ⟨g,hg,b,p,hp⟩ := Catalog.real_orbit_groups_cover n hn
  refine ⟨g,hg,p,?_⟩
  cases b
  · exact Or.inl (he.symm.trans hp.symm)
  · exact Or.inr (he.symm.trans hp.symm)

theorem actual_invariant {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight) :
    Invariant (coordinateMoment (classMoment K μ)) :=
  coordinateMoment_invariant _ (classMoment_equivariant h) (classMoment_compl K μ)
    (classMoment_perm K μ)

theorem actual_box {Ω : Type*} [MeasurableSpace Ω] (K : DecoratedSampler Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Box (coordinateMoment (classMoment K μ)) :=
  fun n p => classMoment_box K μ (graphOfMask n) (p.map edgeAt)

private theorem feeMasks : (feeBlocks.take 156).map RawHost.mask = hostCatalogue.masks := by
  rfl

private theorem feeQuadratic : (feeBlocks.take 156).all (fun h => !h.degreeThree) = true := by decide

private theorem feeMatches {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {host : RawHost} (hh : host ∈ feeBlocks.take 156) :
    host.rawValue (coordinateMoment (classMoment K μ)) =
      evaluateHostPolynomial (coordinateMoment (classMoment K μ)) host.mask
        (Cost.hostPolynomial Cost.UniversalLower.table Cost.UniversalLower.signedWeight
          Cost.UniversalLower.numerator Cost.UniversalLower.denominator host.mask) := by
  let row : Cost.UniversalLower.RawCostHost := ⟨host.mask,host.coefficients⟩
  have hr : row ∈ Cost.UniversalLower.rows := by
    rw [←feeBlocks_matches_cost]
    exact List.mem_map_of_mem hh
  have hc : host.degreeThree = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp feeQuadratic host hh
  rw [rawValue_eq_polynomial]
  have hp : rawHostPolynomial host = row.polynomial := by
    simp [rawHostPolynomial,RawHost.basis,Cost.UniversalLower.RawCostHost.polynomial,hc,row]
  rw [hp]
  exact evaluate_classMoment_eq_of_eval _ _ _
    (Cost.UniversalLower.verified_fee_polynomial row hr)

theorem feeBlocks_actual_zero {Ω : Type*} [MeasurableSpace Ω] {K : DecoratedSampler Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {q : ℝ}
    (h : EffectiveSupport.Sampling.FeasibleDecoratedModel μ q K.color K.weight)
    (hfee : ∀ c, (∫ v, edgeFee K c v ∂(Measure.pi fun _ : FeeSlot => μ)) =
      (19999651:ℝ)/200000000)
    (hi : Integrable (Cost.UniversalLower.feeScore K) (Measure.pi fun _ : Slot => μ))
    (hj : Integrable (Cost.UniversalLower.feeScore K.swap) (Measure.pi fun _ : Slot => μ)) :
    (feeBlocks.map fun host => host.rawValue (coordinateMoment (classMoment K μ))).sum = 0 := by
  conv_lhs => rw [← List.take_append_drop 156 feeBlocks]
  rw [List.map_append,List.sum_append]
  have hz : ((feeBlocks.drop 156).map fun host =>
      host.rawValue (coordinateMoment (classMoment K μ))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨host,hh,rfl⟩ := List.mem_map.mp hx
    exact feeBlocks_cubic_zero _ host hh
  rw [hz,add_zero]
  let f (m : ℕ) : ℝ :=
    evaluateHostPolynomial (coordinateMoment (classMoment K μ)) m
      (Cost.hostPolynomial Cost.UniversalLower.table Cost.UniversalLower.signedWeight
        Cost.UniversalLower.numerator Cost.UniversalLower.denominator m)
  have he : ((feeBlocks.take 156).map fun host =>
       host.rawValue (coordinateMoment (classMoment K μ))) = (feeBlocks.take 156).map (fun host => f host.mask) :=
    List.map_congr_left (fun _ hh => feeMatches hh)
  rw [he]
  change ((feeBlocks.take 156).map (f ∘ RawHost.mask)).sum = 0
  rw [← List.map_map,feeMasks,hostCatalogue.sum_representatives]
  exact Cost.UniversalLower.class_fee_total_zero h _ hostCatalogue.rep_valid hfee hi hj

end Jacobson.Certificate.UniversalLower

