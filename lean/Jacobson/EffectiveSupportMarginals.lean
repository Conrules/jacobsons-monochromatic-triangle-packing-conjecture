import Jacobson.EffectiveSupportIntegral
import Jacobson.TightMeasure

namespace Jacobson.EffectiveSupport

open MeasureTheory Set
open Jacobson.TightMeasure

/-- The slackness data for one color, expressed on its edge-weight measure
and on the joint law of triangle weights. The weight interval may encode
a blue cap. -/
structure TightMarginalData (μ : Measure ℝ) (τ : Measure Triple) (upper : ℝ) : Prop where
  weight_bounds : ∀ᵐ w ∂μ, 0 ≤ w ∧ w ≤ upper
  triangle_feasible : ∀ᵐ x ∂τ, 1 ≤ totalWeight x
  triangle_slack_zero : (∫ x, (totalWeight x-1) ∂τ) = 0
  marginal_le : marginal τ ≤ μ
  edge_residual_zero : (∫ x, x ∂(μ-marginal τ)) = 0

namespace TightMarginalData

variable {μ : Measure ℝ} {τ : Measure Triple} {upper : ℝ}
variable (D : TightMarginalData μ τ upper)
include D

theorem coord_bounds : ∀ᵐ x ∂τ,
    (0 ≤ first x ∧ first x ≤ upper) ∧
    (0 ≤ second x ∧ second x ≤ upper) ∧
    (0 ≤ third x ∧ third x ≤ upper) := by
  have h₁ : Measure.map first τ ≤ marginal τ := by
    unfold marginal
    exact (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have h₂ : Measure.map second τ ≤ marginal τ := by
    unfold marginal
    exact (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have h₃ : Measure.map third τ ≤ marginal τ := by
    unfold marginal
    exact Measure.le_add_left le_rfl
  have ha := ae_of_ae_map measurable_first.aemeasurable (ae_mono (h₁.trans D.marginal_le) D.weight_bounds)
  have hb := ae_of_ae_map measurable_second.aemeasurable (ae_mono (h₂.trans D.marginal_le) D.weight_bounds)
  have hc := ae_of_ae_map measurable_third.aemeasurable (ae_mono (h₃.trans D.marginal_le) D.weight_bounds)
  exact ha.and (hb.and hc)

theorem tight [IsFiniteMeasure τ] (hupper : upper ≤ 1) :
    ∀ᵐ x ∂τ, totalWeight x = 1 := by
  have hbound : ∀ᵐ x ∂τ, 0 ≤ totalWeight x-1 ∧ totalWeight x-1 ≤ 3 := by
    filter_upwards [D.coord_bounds, D.triangle_feasible] with x hx hfeas
    refine ⟨sub_nonneg.mpr hfeas, ?_⟩
    unfold totalWeight
    linarith only [hx.1.2,hx.2.1.2,hx.2.2.2,hupper]
  have hmeas : Measurable (fun x => totalWeight x-1) :=
    ((measurable_first.add measurable_second).add measurable_third).sub_const 1
  exact ae_tight_of_zero_triangle_slack τ D.triangle_feasible
    (TightWeights.integrable_bounded hmeas hbound) D.triangle_slack_zero

def asTightWeights [IsFiniteMeasure τ] (hupper : upper ≤ 1) : TightWeights τ where
  a := first
  b := second
  c := third
  meas_a := measurable_first
  meas_b := measurable_second
  meas_c := measurable_third
  tight := by
    filter_upwards [D.coord_bounds,D.tight hupper] with x hx ht
    exact ⟨hx.1.1,hx.2.1.1,hx.2.2.1,ht⟩

theorem cap [IsFiniteMeasure τ] (hupper : upper ≤ 1) :
    ∀ᵐ x ∂τ, (D.asTightWeights hupper).a x ≤ upper ∧
      (D.asTightWeights hupper).b x ≤ upper ∧
      (D.asTightWeights hupper).c x ≤ upper :=
  D.coord_bounds.mono fun _ h => ⟨h.1.2,h.2.1.2,h.2.2.2⟩

theorem integral_test [IsFiniteMeasure μ] [IsFiniteMeasure τ] (hupper : upper ≤ 1)
    {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : f 0 = 0)
    (hbound : ∀ w ∈ Icc 0 upper, 0 ≤ f w ∧ f w ≤ 1) :
    (∫ w, f w ∂μ) = ∫ x, (f (first x) + f (second x) + f (third x)) ∂τ := by
  have hsub : μ-marginal τ ≤ μ := Measure.sub_le
  have hf : Integrable f μ :=
    TightWeights.integrable_bounded hfm (D.weight_bounds.mono hbound)
  have hid : Integrable id μ := TightWeights.integrable_bounded measurable_id
    (D.weight_bounds.mono fun _ hw => ⟨hw.1, hw.2.trans hupper⟩)
  exact tight_edge_marginal_integral μ τ D.marginal_le
    (ae_mono hsub (D.weight_bounds.mono fun _ hw => hw.1))
    (hid.mono_measure hsub) D.edge_residual_zero hfm hf hf0

end TightMarginalData

/-- Apply complementary slackness to the high-weight indicator, the
variance test, and the clipped support test, without a continuity
assumption at the high-weight threshold. -/
theorem packedBudget_of_tight_marginals
    {μR μB : Measure ℝ} {τR τB : Measure Triple}
    [IsFiniteMeasure μR] [IsFiniteMeasure μB] [IsFiniteMeasure τR] [IsFiniteMeasure τB]
    {q t : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (R : TightMarginalData μR τR 1) (B : TightMarginalData μB τB q)
    (hR : τR.real univ = t) (hB : τB.real univ = t) :
    PackedBudget q t (∫ x, variance x ∂μR) (∫ x, variance x ∂μB)
      (∫ x, high x ∂μR) (∫ x, high x ∂μB) (∫ x, clipped (1-q) x ∂μB) := by
  let r := R.asTightWeights le_rfl
  let b := B.asTightWeights hq₁.le
  have hVR : (∫ x, variance x ∂μR) = ∫ x, r.defectFunction x ∂τR :=
    R.integral_test le_rfl (TightWeights.measurable_variance measurable_id) (by simp [variance])
      (fun _ hx => TightWeights.variance_bounds hx.1 hx.2)
  have hVB : (∫ x, variance x ∂μB) = ∫ x, b.defectFunction x ∂τB :=
    B.integral_test hq₁.le (TightWeights.measurable_variance measurable_id) (by simp [variance])
      (fun _ hx => TightWeights.variance_bounds hx.1 (hx.2.trans hq₁.le))
  have hHigh₀ : high 0 = 0 := by norm_num [high]
  have hHigh (x : ℝ) : 0 ≤ high x ∧ high x ≤ 1 := by
    unfold high
    split <;> norm_num
  have hHR : (∫ x, high x ∂μR) = ∫ x, r.highFunction x ∂τR :=
    R.integral_test le_rfl (TightWeights.measurable_high measurable_id) hHigh₀ (fun _ _ => hHigh _)
  have hHB : (∫ x, high x ∂μB) = ∫ x, b.highFunction x ∂τB :=
    B.integral_test hq₁.le (TightWeights.measurable_high measurable_id) hHigh₀ (fun _ _ => hHigh _)
  have hsupport := B.integral_test (f := clipped (1-q)) hq₁.le
    (TightWeights.measurable_clipped measurable_id _) (by simp [clipped])
    (fun x hx => ⟨le_min (div_nonneg hx.1 (sub_nonneg.mpr hq₁.le)) zero_le_one, min_le_right _ _⟩)
  have hs : (∫ x, clipped (1-q) x ∂μB) = ∫ x, b.supportFunction q x ∂τB := by
    simpa only [TightWeights.supportFunction, extraSupport, sub_add_cancel, b,
      TightMarginalData.asTightWeights] using hsupport
  rw [hVR,hVB,hHR,hHB,hs]
  exact packedBudget_of_measures r b hq₀ hq₁ hR hB (B.cap hq₁.le)

#print axioms TightMarginalData.asTightWeights
#print axioms packedBudget_of_tight_marginals

end Jacobson.EffectiveSupport
