import Jacobson.EffectiveSupportSamplingBridge

namespace Jacobson.EffectiveSupport.Sampling

open MeasureTheory Set
open Jacobson.TightMeasure

variable {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} {color : Ω × Ω × Ω → Bool} {weight : Ω × Ω × Ω → ℝ}

theorem FeasibleDecoratedModel.weakenCap {q q' : ℝ}
    (M : FeasibleDecoratedModel μ q color weight) (hq : q ≤ q') :
    FeasibleDecoratedModel μ q' color weight :=
  ⟨M.color_measurable,M.weight_measurable,M.weight_bound,M.symmetric,
    M.cap.mono fun _ hx hblue => (hx hblue).trans hq,M.triangle⟩

private theorem weaken_marginal_cap {ν : Measure ℝ} {τ : Measure Triple} {q q' : ℝ}
    (D : TightMarginalData ν τ q) (hq : q ≤ q') : TightMarginalData ν τ q' :=
  ⟨D.weight_bounds.mono fun _ hx => ⟨hx.1,hx.2.trans hq⟩,
    D.triangle_feasible,D.triangle_slack_zero,D.marginal_le,D.edge_residual_zero⟩

variable [IsProbabilityMeasure μ]

/-- Exclusion at the first cap, directly from a feasible decorated seed
model and its two tight measures. The finite covers are constructed
inside the proof. -/
theorem excludeKernelAt4966 {τR τB : Measure Triple} [IsFiniteMeasure τR] [IsFiniteMeasure τB]
    (M : FeasibleDecoratedModel μ (2483/2517) color weight)
    {t : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (R : TightMarginalData (colorWeightLaw μ color weight false) τR 1)
    (B : TightMarginalData (colorWeightLaw μ color weight true) τB (2483/2517))
    (hR : τR.real univ = t) (hB : τB.real univ = t)
    (hV : (∫ x, variance x ∂colorWeightLaw μ color weight false) +
      (∫ x, variance x ∂colorWeightLaw μ color weight true) ≤ 3297/1000000 + 1/5 - 2*baseCost) :
    False := by
  obtain ⟨samples⟩ := M.exists_capped_samples (by norm_num)
  exact excludeMarginalAt4966 ht₀ ht₁ hV R B hR hB samples

/-- Exclusion at the second cap with the sharper variance bound. -/
theorem excludeKernelAt4982 {τR τB : Measure Triple} [IsFiniteMeasure τR] [IsFiniteMeasure τB]
    (M : FeasibleDecoratedModel μ (2491/2509) color weight)
    {t : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (R : TightMarginalData (colorWeightLaw μ color weight false) τR 1)
    (B : TightMarginalData (colorWeightLaw μ color weight true) τB (2491/2509))
    (hR : τR.real univ = t) (hB : τB.real univ = t)
    (hV : (∫ x, variance x ∂colorWeightLaw μ color weight false) +
      (∫ x, variance x ∂colorWeightLaw μ color weight true) ≤ 219/125000 + 1/5 - 2*baseCost) :
    False := by
  obtain ⟨samples⟩ := M.exists_capped_samples (by norm_num)
  exact excludeMarginalAt4982 ht₀ ht₁ hV R B hR hB samples

/-- First multiplier comparison in the manuscript. -/
theorem theta_gt4966 {τR τB : Measure Triple} [IsFiniteMeasure τR] [IsFiniteMeasure τB]
    {θ t : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (M : FeasibleDecoratedModel μ (θ/(1-θ)) color weight)
    (R : TightMarginalData (colorWeightLaw μ color weight false) τR 1)
    (B : TightMarginalData (colorWeightLaw μ color weight true) τB (θ/(1-θ)))
    (hR : τR.real univ = t) (hB : τB.real univ = t)
    (hV : (∫ x, variance x ∂colorWeightLaw μ color weight false) +
      (∫ x, variance x ∂colorWeightLaw μ color weight true) ≤ 3297/1000000 + 1/5 - 2*baseCost) :
    2483/5000 < θ := by
  by_contra! hθ
  have hq := monotone_blue_cap hθ (by norm_num : (2483/5000 : ℝ) < 1)
  have hq' : θ/(1-θ) ≤ 2483/2517 := hq.trans_eq (by norm_num)
  exact excludeKernelAt4966 (M.weakenCap hq') ht₀ ht₁ R (weaken_marginal_cap B hq') hR hB hV

/-- Second multiplier comparison in the manuscript. -/
theorem theta_gt4982 {τR τB : Measure Triple} [IsFiniteMeasure τR] [IsFiniteMeasure τB]
    {θ t : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (M : FeasibleDecoratedModel μ (θ/(1-θ)) color weight)
    (R : TightMarginalData (colorWeightLaw μ color weight false) τR 1)
    (B : TightMarginalData (colorWeightLaw μ color weight true) τB (θ/(1-θ)))
    (hR : τR.real univ = t) (hB : τB.real univ = t)
    (hV : (∫ x, variance x ∂colorWeightLaw μ color weight false) +
      (∫ x, variance x ∂colorWeightLaw μ color weight true) ≤ 219/125000 + 1/5 - 2*baseCost) :
    2491/5000 < θ := by
  by_contra! hθ
  have hq := monotone_blue_cap hθ (by norm_num : (2491/5000 : ℝ) < 1)
  have hq' : θ/(1-θ) ≤ 2491/2509 := hq.trans_eq (by norm_num)
  exact excludeKernelAt4982 (M.weakenCap hq') ht₀ ht₁ R (weaken_marginal_cap B hq') hR hB hV

#print axioms excludeKernelAt4966
#print axioms excludeKernelAt4982
#print axioms theta_gt4966
#print axioms theta_gt4982

end Jacobson.EffectiveSupport.Sampling
