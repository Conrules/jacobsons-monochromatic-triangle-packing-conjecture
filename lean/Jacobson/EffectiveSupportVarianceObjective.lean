import Jacobson.EffectiveSupportFinitePadding
import Jacobson.CertificateVarianceObjective

namespace Jacobson.Certificate.Sampling

open MeasureTheory
open Jacobson.EffectiveSupport Jacobson.EffectiveSupport.Sampling
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (K : DecoratedSampler Ω)
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem variance_integrable (e : EdgeSlot) :
    Integrable (fun u : Slot → Ω => variance (K.weight (fullSeed u e.val))) (seedLaw μ Slot) := by
  have hm : Measurable (fun u : Slot → Ω => K.weight (fullSeed u e.val)) :=
    K.measurable_weight.comp ((measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  exact TightWeights.integrable_bounded (TightWeights.measurable_variance hm)
    (Filter.Eventually.of_forall fun u => TightWeights.variance_bounds
      (K.bounded_weight (fullSeed u e.val)).1 (K.bounded_weight (fullSeed u e.val)).2)

def varianceScore (threshold : ℝ) (u : Slot → Ω) : ℝ :=
  15*threshold-∑ e : EdgeSlot, variance (K.weight (fullSeed u e.val))

theorem varianceScore_integrable (threshold : ℝ) :
    Integrable (varianceScore K threshold) (seedLaw μ Slot) :=
  (integrable_const _).sub (integrable_finsetSum _ fun e _ => variance_integrable K μ e)

/-- The exact ordered normalization of the objective in the two
variance certificates. Every one of the fifteen sampled edges has
the same one-edge law. -/
noncomputable def varianceObjective (threshold : ℝ) : ℝ :=
  ∫ u : Slot → Ω, varianceScore K threshold u ∂seedLaw μ Slot

theorem varianceObjective_eq (threshold : ℝ) :
    varianceObjective K μ threshold = 15*(threshold-
      ∫ u : FeeSlot → Ω, variance (K.weight (feeSeed u)) ∂seedLaw μ FeeSlot) := by
  unfold varianceObjective varianceScore
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun e _ => variance_integrable K μ e),
    integral_const,show (∫ u : Slot → Ω, ∑ e : EdgeSlot, variance (K.weight (fullSeed u e.val))
      ∂seedLaw μ Slot) = _ from six_edge_variance K μ]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul,defect,variance]
  ring

/-- A four-vertex test on the designated spare coordinates is
independent of the variance in the extra edge. -/
theorem integral_localized_variance (e : EdgeSlot) (φ : (TestSlot → Ω) → ℝ)
    (hφ : Measurable φ) (v : ℝ) :
    (∫ u : Slot → Ω, φ (fun i => u (coordinates e (.inl i))) *
      (v-variance (K.weight (fullSeed u e.val))) ∂seedLaw μ Slot) =
      (∫ a : TestSlot → Ω, φ a ∂seedLaw μ TestSlot)*
      (v-∫ a : FeeSlot → Ω, variance (K.weight (feeSeed a)) ∂seedLaw μ FeeSlot) := by
  let le : TestSlot → Slot := fun i => coordinates e (.inl i)
  let re : FeeSlot → Slot := fun i => coordinates e (.inr i)
  let ψ (a : FeeSlot → Ω) := v-variance (K.weight (feeSeed a))
  have hl : Function.Injective le := (coordinates e).injective.comp Sum.inl_injective
  have hr : Function.Injective re := (coordinates e).injective.comp Sum.inr_injective
  have hd (i : TestSlot) (j : FeeSlot) : le i ≠ re j := fun h =>
    Sum.inl_ne_inr ((coordinates e).injective h)
  have hψ₀ : Measurable (fun a : FeeSlot → Ω => variance (K.weight (feeSeed a))) :=
    TightWeights.measurable_variance (K.measurable_weight.comp measurable_tripleSeed)
  have hψ : Measurable ψ := measurable_const.sub hψ₀
  have hi : Integrable (fun a : FeeSlot → Ω => variance (K.weight (feeSeed a))) (seedLaw μ FeeSlot) :=
    TightWeights.integrable_bounded hψ₀ (Filter.Eventually.of_forall fun a =>
      TightWeights.variance_bounds (K.bounded_weight (feeSeed a)).1 (K.bounded_weight (feeSeed a)).2)
  change (∫ u : Slot → Ω, φ (fun i => u (le i))*ψ (fun i => u (re i)) ∂seedLaw μ Slot) = _
  rw [integral_disjoint_coordinates μ le re hl hr hd φ ψ hφ hψ]
  unfold ψ
  rw [integral_sub (integrable_const _) hi, integral_const]
  simp

#print axioms varianceObjective_eq
#print axioms integral_localized_variance

end Jacobson.Certificate.Sampling

namespace Jacobson.FiniteModel

open MeasureTheory Certificate.Sampling
open EffectiveSupport EffectiveSupport.Sampling
open scoped Topology

variable {V : Type} [Fintype V]

/-- The actual six-vertex variance objective realized on a finite
probability model. -/
noncomputable def sampledVarianceObjective (M : FiniteModel V) (a : ℝ) : ℝ :=
  letI : MeasurableSpace V := ⊤
  letI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  varianceObjective M.sampler M.seedMeasure a

theorem sampledVarianceObjective_eq (M : FiniteModel V) (a : ℝ) :
    M.sampledVarianceObjective a = 15*(a-M.weightVariance) := by
  let : MeasurableSpace V := ⊤
  let : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  change varianceObjective M.sampler M.seedMeasure a = _
  rw [varianceObjective_eq]
  have h : (∫ v : FeeSlot → V, variance (M.sampler.weight (feeSeed v)) ∂seedLaw M.seedMeasure FeeSlot) =
      M.weightVariance := finite_sampler_variance M
  rw [h]

end Jacobson.FiniteModel

namespace Jacobson.EffectiveSupport.Sampling.SequencePadding

open Filter MomentLimit FiniteModel
open scoped Topology

/-- A nonnegative limiting certificate objective is precisely a
variance bound with vanishing tolerance on this padded sequence. -/
theorem variance_bounds_of_objective {S : ℕ → Example} (P : SequencePadding S)
    {l : Filter ℕ} {a L : ℝ}
    (hL : Tendsto (fun n => (P.model n).sampledVarianceObjective a) l (𝓝 L))
    (hPos : 0 ≤ L) :
    ∀ ε > 0, ∀ᶠ n in l, (P.model n).weightVariance ≤ a+ε := by
  intro ε hε
  have h : -15*ε < L := by linarith only [hPos,hε]
  filter_upwards [tendsto_const_nhds.eventually_lt hL h] with n hn
  rw [sampledVarianceObjective_eq] at hn
  linarith only [hn]

#print axioms variance_bounds_of_objective

end Jacobson.EffectiveSupport.Sampling.SequencePadding
