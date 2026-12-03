import Jacobson.EffectiveSupportPentagonPolynomial
import Jacobson.EffectiveSupportFiniteOrientation
import Jacobson.PentagonReindex

namespace Jacobson.Certificate.Sampling

open MeasureTheory Relabeling Local LightPentagon
open EffectiveSupport EffectiveSupport.Sampling MomentLimit
open scoped BigOperators

noncomputable local instance lightClassFintype :
    Fintype (MulAction.orbitRel.Quotient SixPermutations SixHosts) := Fintype.ofFinite _

theorem sample_omission_relabel (g : SixPermutations) (o : Fin 6) :
    ∃ p : Equiv.Perm (Fin 5), ∀ i, g (o.succAbove i) = (g o).succAbove (p i) := by
  have he (i : Fin 5) : ∃ j : Fin 5, (g o).succAbove j = g (o.succAbove i) :=
    Fin.exists_succAbove_eq (g.injective.ne (Fin.succAbove_ne o i))
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j h
    apply Fin.succAbove_right_injective
    apply g.injective
    rw [← hf i,← hf j,h]
  exact ⟨Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩,fun i => (hf i).symm⟩

theorem pentagonBit_relabel {V : Type} [Fintype V] (M : FiniteModel V) (a : Fin 5 → V)
    (p : Equiv.Perm (Fin 5)) : M.pentagonBit (a ∘ p) = M.pentagonBit a := by
  apply Bool.eq_iff_iff.mpr
  simp only [M.pentagonBit_true,FiniteModel.PentagonPattern]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨e.trans p,h⟩
  · rintro ⟨e,h⟩
    refine ⟨e.trans p.symm,fun i j hij => ?_⟩
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply] using h i j hij

private theorem swapColor_bool {V : Type} [Fintype V] (M : FiniteModel V) (x y : V) :
    FiniteModel.asBool (M.swapColors.color x y) = !(FiniteModel.asBool (M.color x y)) := by
  cases h : M.color x y <;> simp [FiniteModel.swapColors,FiniteModel.other,FiniteModel.asBool,h]

theorem pentagonBit_swap {V : Type} [Fintype V] (M : FiniteModel V) (a : Fin 5 → V) :
    M.swapColors.pentagonBit a = M.pentagonBit a := by
  apply Bool.eq_iff_iff.mpr
  simp only [FiniteModel.pentagonBit_true,FiniteModel.PentagonPattern,swapColor_bool]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨Pentagon.blueOrder.trans e,fun i j hij => ?_⟩
    have he := h (Pentagon.blueOrder i) (Pentagon.blueOrder j) (Pentagon.blueOrder.injective.ne hij)
    rw [Pentagon.blueOrder_complements hij] at he
    simpa only [Bool.not_not,Equiv.trans_apply] using congrArg Bool.not he
  · rintro ⟨e,h⟩
    refine ⟨Pentagon.blueOrder.trans e,fun i j hij => ?_⟩
    simp only [Equiv.trans_apply,h _ _ (Pentagon.blueOrder.injective.ne hij),
      Pentagon.blueOrder_complements hij,Bool.not_not]

theorem finiteLightScore_relabel (S : Example) [MeasurableSpace S.V] (g : SixPermutations)
    (u : Slot → S.V) : finiteLightScore S (permuteDraw g u) = finiteLightScore S u := by
  let f (o : Fin 6) := scoreAt (1/10) (S.model.pentagonBit (fun i => u (omissionSlots o i)))
    (S.model.pentagonTupleWeight (fun i => u (omissionSlots o i)))
  have he (o : Fin 6) :
      scoreAt (1/10) (S.model.pentagonBit (fun i => permuteDraw g u (omissionSlots o i)))
        (S.model.pentagonTupleWeight (fun i => permuteDraw g u (omissionSlots o i))) = f (g o) := by
    obtain ⟨p,hp⟩ := sample_omission_relabel g o
    let a (i : Fin 5) := u (omissionSlots (g o) i)
    have hA : (fun i => permuteDraw g u (omissionSlots o i)) = a ∘ p := by
      funext i
      unfold a
      change permuteDraw g u ((o.succAbove i).castAdd 15) = u (((g o).succAbove (p i)).castAdd 15)
      rw [permuteDraw_apply,slotPerm_vertex,hp i]
    rw [hA,pentagonBit_relabel,FiniteModel.pentagonTupleWeight_relabel]
  unfold finiteLightScore
  simp only [he]
  rw [Equiv.sum_comp g f]

abbrev swappedExample (S : Example) : Example := ⟨S.V,S.finite,S.model.swapColors⟩

theorem sampler_swap (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V] :
    (swappedExample S).model.sampler = S.model.sampler.swap := by
  change S.model.swapColors.sampler = S.model.sampler.swap
  unfold FiniteModel.sampler DecoratedSampler.swap
  congr 1
  funext p
  exact swapColor_bool S.model p.1 p.2.1

private theorem finiteLightScore_swap (S : Example) (u : Slot → S.V) :
    finiteLightScore (swappedExample S) u = finiteLightScore S u := by
  unfold finiteLightScore
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  change scoreAt (1/10) (S.model.swapColors.pentagonBit _) _ = _
  rw [pentagonBit_swap]
  rfl

private theorem integral_host_light (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (mask : ℕ) :
    scoreIntegral S.model.sampler S.model.seedMeasure (graphOfMask mask)
        (fun u => polynomialValue (coordinateWeight S.model.sampler u) (lightPentagonPolynomial mask)) =
      60*scoreIntegral S.model.sampler S.model.seedMeasure (graphOfMask mask) (finiteLightScore S) := by
  unfold scoreIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => by
    by_cases h : sampledHost S.model.sampler u = graphOfMask mask
    · simp only [onHostScore,if_pos h,lightPentagonPolynomial_onHost S u mask h]
    · simp only [onHostScore,if_neg h,mul_zero]

/-- Permutation orbits and color symmetrization leave the light-root
objective equal to the five-draw mean on the original sample. -/
theorem class_light_total (S : Example) [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (mask : MulAction.orbitRel.Quotient SixPermutations SixHosts → ℕ)
    (catalogue : Function.LeftInverse Quotient.mk'' (fun a => graphOfMask (mask a))) :
    (∑ a, evaluateHostPolynomial (coordinateMoment (classMoment S.model.sampler S.model.seedMeasure))
      (mask a) (lightPentagonPolynomial (mask a))) = 60*S.meanPentagonScore (1/10) := by
  let rep (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) := graphOfMask (mask a)
  let K := S.model.sampler
  let μ := S.model.seedMeasure
  have hi : Integrable (finiteLightScore S) (Measure.pi fun _ : Slot => μ) := .of_finite
  have hinv (g : SixPermutations) :
      (fun u => finiteLightScore S (permuteDraw g u)) =ᵐ[Measure.pi fun _ : Slot => μ] finiteLightScore S :=
    Filter.Eventually.of_forall (finiteLightScore_relabel S g)
  have h := invariant_score_orbit_sum S.model.sampler_feasible rep catalogue (finiteLightScore S) hi hinv
  have hs := invariant_score_orbit_sum (Cost.UniversalLower.swap_feasible S.model.sampler_feasible)
    rep catalogue (finiteLightScore S) hi hinv
  have hswap (m : ℕ) :
      scoreIntegral K.swap μ (graphOfMask m) (fun u =>
        polynomialValue (coordinateWeight K.swap u) (lightPentagonPolynomial m)) =
      60*scoreIntegral K.swap μ (graphOfMask m) (finiteLightScore S) := by
    have he := integral_host_light (swappedExample S) m
    change scoreIntegral (swappedExample S).model.sampler μ (graphOfMask m) (fun u =>
      polynomialValue (coordinateWeight (swappedExample S).model.sampler u)
        (lightPentagonPolynomial m)) =
      60*scoreIntegral (swappedExample S).model.sampler μ (graphOfMask m)
        (finiteLightScore (swappedExample S)) at he
    rw [sampler_swap S,funext (finiteLightScore_swap S)] at he
    exact he
  have he (a : MulAction.orbitRel.Quotient SixPermutations SixHosts) :
      evaluateHostPolynomial (coordinateMoment (classMoment K μ)) (mask a)
        (lightPentagonPolynomial (mask a)) =
        60*(((orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) (finiteLightScore S)+
          (orbitCard (rep a):ℝ)*scoreIntegral K.swap μ (rep a) (finiteLightScore S))/2) := by
    rw [evaluate_classMoment]
    rw [show scoreIntegral K μ (graphOfMask (mask a)) _ = _ from integral_host_light S (mask a),
      hswap]
    change (orbitCard (rep a):ℝ)*((60*scoreIntegral K μ (rep a) (finiteLightScore S)+
      60*scoreIntegral K.swap μ (rep a) (finiteLightScore S))/2) = _
    ring
  change (∑ a, evaluateHostPolynomial (coordinateMoment (classMoment K μ))
    (mask a) (lightPentagonPolynomial (mask a))) = _
  rw [Finset.sum_congr rfl (fun a _ => he a),← Finset.mul_sum,← Finset.sum_div,
    Finset.sum_add_distrib]
  change (∑ a, (orbitCard (rep a):ℝ)*scoreIntegral K μ (rep a) (finiteLightScore S)) = _ at h
  change (∑ a, (orbitCard (rep a):ℝ)*scoreIntegral K.swap μ (rep a) (finiteLightScore S)) = _ at hs
  rw [h,hs]
  have hpol : (∫ u, finiteLightScore S u ∂(Measure.pi fun _ : Slot => μ)) = S.meanPentagonScore (1/10) :=
    integral_light_omission_average S (1/10)
  rw [hpol]
  ring

#print axioms finiteLightScore_relabel
#print axioms class_light_total

end Jacobson.Certificate.Sampling

