import Jacobson.CertificateModelFeasible
import Jacobson.EffectiveSupportFiniteModelLaws

/-! The objective of the variance certificates is exactly the mean of the
one-edge variance defect across all fifteen edges of the six-point draw. -/
namespace Jacobson.Certificate.Sampling

open MeasureTheory EffectiveSupport.Sampling
open scoped BigOperators
variable {Ω : Type*} [MeasurableSpace Ω]

theorem integrate_fullSeed (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : EdgeSlot) (f : Ω × Ω × Ω → ℝ) (hf : Measurable f) :
    (∫ u, f (fullSeed u p.val) ∂(Measure.pi fun _ : Slot => μ)) =
      ∫ v, f (feeSeed v) ∂(Measure.pi fun _ : FeeSlot => μ) := by
  have hi : Function.Injective (feeSlots p) := by
    intro i j h
    exact Sum.inr.inj ((coordinates_bijective p).1 (show coordinateMap p (.inr i) = _ from h))
  have hm : Measurable (fun v : FeeSlot → Ω => f (feeSeed v)) :=
    hf.comp ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  exact integral_selected_coordinates μ (feeSlots p) hi (fun v => f (feeSeed v)) hm

def defect (x : ℝ) : ℝ := x*(1-x)

theorem six_edge_variance (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ u, (∑ p : EdgeSlot, defect (K.weight (fullSeed u p.val)))
      ∂(Measure.pi fun _ : Slot => μ)) =
      15 * (∫ v, defect (K.weight (feeSeed v)) ∂(Measure.pi fun _ : FeeSlot => μ)) := by
  let f (v : Ω × Ω × Ω) := defect (K.weight v)
  have hf : Measurable f := K.measurable_weight.mul (measurable_const.sub K.measurable_weight)
  have hi (p : EdgeSlot) : Integrable (fun u : Slot → Ω => f (fullSeed u p.val))
      (Measure.pi fun _ : Slot => μ) := by
    have hMeas : Measurable (fun u : Slot → Ω => f (fullSeed u p.val)) :=
      hf.comp ((measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
    apply Integrable.of_bound hMeas.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun u => by
      let x := K.weight (fullSeed u p.val)
      have hx := K.bounded_weight (fullSeed u p.val)
      change ‖x*(1-x)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]
      exact (mul_le_mul hx.2 (by linarith [hx.1] : 1-x ≤ 1) (by linarith [hx.2]) zero_le_one).trans_eq (mul_one _)
  change (∫ u, ∑ p : EdgeSlot, f (fullSeed u p.val) ∂_) = _
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp_rw [integrate_fullSeed μ _ f hf]
  simp [f,nsmul_eq_mul]

theorem finite_sampler_variance {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (M : FiniteModel A) :
    (∫ v, defect (M.sampler.weight (feeSeed v)) ∂(Measure.pi fun _ : FeeSlot => M.seedMeasure)) =
      M.weightVariance := by
  let f (p : A×A) := defect (M.weight p.1 p.2)
  let g (i : Fin 2 → A) := f (i 0,i 1)
  have hp (v : FeeSlot → A) : defect (M.sampler.weight (feeSeed v)) =
    g (fun i : Fin 2 => v i.castSucc) := rfl
  simp_rw [hp]
  rw [integral_selected_coordinates M.seedMeasure Fin.castSucc (Fin.castSucc_injective 2) g
    (measurable_of_countable _)]
  have hpair := (measurePreserving_piFinTwo (fun _ : Fin 2 => M.seedMeasure)).integral_comp' f
  change (∫ i, g i ∂_) = _
  calc
    _ = ∫ p, f p ∂M.seedMeasure.prod M.seedMeasure := hpair
    _ = ∫ x, ∫ y, f (x,y) ∂M.seedMeasure ∂M.seedMeasure := integral_prod f .of_finite
    _ = _ := by simp_rw [M.integral_seedMeasure]; rfl

theorem finite_six_edge_variance {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (M : FiniteModel A) :
    (∫ u, (∑ p : EdgeSlot, defect (M.sampler.weight (fullSeed u p.val)))
      ∂(Measure.pi fun _ : Slot => M.seedMeasure)) = 15 * M.weightVariance := by
  rw [six_edge_variance,finite_sampler_variance]

end Jacobson.Certificate.Sampling
