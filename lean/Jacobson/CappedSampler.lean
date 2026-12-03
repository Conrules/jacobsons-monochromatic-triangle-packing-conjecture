import Jacobson.CappedReduction
import Jacobson.FiniteSampler

namespace Jacobson.CappedReduction

open MeasureTheory EffectiveSupport.Sampling SwitchOptimization

variable {V : Type} [Fintype V]

/-- The replacement-price inequality bounds the weight of each blue
edge whose endpoints have positive mass. -/
theorem blue_weight_le_of_edgeCapped (M : FiniteModel V) {q : ℝ}
    (hq : q < 1) (hcap : EdgeCapped M q) {x y : V}
    (hx : 0 < M.vertexMass x) (hy : 0 < M.vertexMass y)
    (hc : M.color x y = .blue) : M.weight x y ≤ q/(1-q) := by
  have h := hcap x y hx hy
  simp [oldPrice,altPrice,FiniteModel.colorWeight,switched,hc] at h
  exact (le_div_iff₀ (sub_pos.mpr hq)).2 (by simpa only [mul_comm] using h)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

/-- A finite sampler draws only vertices of positive mass almost surely. -/
theorem ae_positive_vertexMass (M : FiniteModel V) :
    ∀ᵐ x ∂M.seedMeasure, 0 < M.vertexMass x := by
  rw [ae_iff]
  change M.vertexPMF.toMeasure {x | ¬ 0 < M.vertexMass x} = 0
  have hm : MeasurableSet {x : V | ¬ 0 < M.vertexMass x} :=
    (Set.to_countable _).measurableSet
  apply (M.vertexPMF.toMeasure_apply_eq_zero_iff hm).2
  refine Set.disjoint_left.mpr fun x hs hnot => ?_
  have hzero : M.vertexMass x = 0 :=
    le_antisymm (le_of_not_gt hnot) (M.vertexMass_nonneg x)
  exact ((M.vertexPMF.mem_support_iff x).1 hs) (by
    simp [FiniteModel.vertexPMF,hzero])

/-- EdgeCapped transfers to the blue cap on the actual product sampler.
No condition on zero-mass vertices is needed. -/
theorem sampler_feasible_of_edgeCapped (M : FiniteModel V) {q : ℝ}
    (hq : q < 1) (hcap : EdgeCapped M q) :
    FeasibleDecoratedModel M.seedMeasure (q/(1-q)) M.sampler.color M.sampler.weight := by
  let μ := M.seedMeasure
  have he (i : Fin 3) : ∀ᵐ u ∂seedLaw μ (Fin 3), 0 < M.vertexMass (u i) :=
    (measurePreserving_eval (fun _ : Fin 3 => μ) i).quasiMeasurePreserving.ae
      (ae_positive_vertexMass M)
  let F := M.sampler_feasible
  refine ⟨F.color_measurable,F.weight_measurable,F.weight_bound,F.symmetric,?_,F.triangle⟩
  filter_upwards [he 0,he 1] with u h₀ h₁ hc
  change FiniteModel.asBool (M.color (u 0) (u 1)) = true at hc
  have hblue : M.color (u 0) (u 1) = .blue := by
    cases h : M.color (u 0) (u 1) <;> simp [h,FiniteModel.asBool] at hc ⊢
  exact blue_weight_le_of_edgeCapped M hq hcap h₀ h₁ hblue

#print axioms blue_weight_le_of_edgeCapped
#print axioms ae_positive_vertexMass
#print axioms sampler_feasible_of_edgeCapped

end Jacobson.CappedReduction
