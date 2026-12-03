import Jacobson.ModelPadding
import Jacobson.CertificateCostRealization
import Jacobson.EffectiveSupportSampler
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! The same finite model as a weighted graph and as a measurable sampler.
The third edge seed is unused for these deterministic edge decorations. -/

namespace Jacobson.FiniteModel

open MeasureTheory Certificate.Sampling
open EffectiveSupport.Sampling

variable {V : Type*} [Fintype V]

noncomputable def vertexPMF (M : FiniteModel V) : PMF V :=
  PMF.ofFintype (fun x => ENNReal.ofReal (M.vertexMass x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => M.vertexMass_nonneg x), M.vertexMass_total]
    simp)

variable [MeasurableSpace V] [MeasurableSingletonClass V]

noncomputable def seedMeasure (M : FiniteModel V) : Measure V := M.vertexPMF.toMeasure

instance (M : FiniteModel V) : IsProbabilityMeasure M.seedMeasure :=
  inferInstanceAs (IsProbabilityMeasure M.vertexPMF.toMeasure)

theorem integral_seedMeasure (M : FiniteModel V) (f : V → ℝ) :
    (∫ v, f v ∂M.seedMeasure) = FlagSampling.expect M.vertexMass f := by
  rw [seedMeasure, PMF.integral_eq_sum]
  simp only [vertexPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (M.vertexMass_nonneg _),
    smul_eq_mul, FlagSampling.expect]

def asBool : Color → Bool | .red => false | .blue => true
def fromBool : Bool → Color | false => .red | true => .blue

private theorem asBool_inj {a b : Color} (h : asBool a = asBool b) : a = b := by
  cases a <;> cases b <;> simp_all [asBool]

noncomputable def sampler (M : FiniteModel V) : DecoratedSampler V where
  color v := asBool (M.color v.1 v.2.1)
  weight v := M.weight v.1 v.2.1
  measurable_color := measurable_of_countable _
  measurable_weight := measurable_of_countable _
  bounded_weight _ := ⟨M.weight_nonneg _ _, M.weight_le_one _ _⟩

theorem sampler_feasible (M : FiniteModel V) :
    FeasibleDecoratedModel M.seedMeasure 1 M.sampler.color M.sampler.weight where
  color_measurable := M.sampler.measurable_color
  weight_measurable := M.sampler.measurable_weight
  weight_bound := M.sampler.bounded_weight
  symmetric := Filter.Eventually.of_forall (fun _ =>
    ⟨congrArg asBool (M.color_symm _ _), M.weight_symm _ _⟩)
  cap := Filter.Eventually.of_forall (fun _ _ => M.weight_le_one _ _)
  triangle := Filter.Eventually.of_forall (fun _ h₁ h₂ =>
    M.covers _ _ _ (asBool_inj h₁) (asBool_inj h₂))

theorem sampler_edge_fee (M : FiniteModel V) (c : Bool) :
    (∫ u, edgeFee M.sampler c u ∂(Measure.pi fun _ : FeeSlot => M.seedMeasure)) =
      M.fee (fromBool c) := by
  let f (p : V × V) := M.colorWeight (fromBool c) p.1 p.2
  let g (u : Fin 2 → V) := f (u 0,u 1)
  have hp (u : FeeSlot → V) : edgeFee M.sampler c u = g (fun i : Fin 2 => u i.castSucc) := by
    change (if asBool (M.color (u 0) (u 1)) = c then M.weight (u 0) (u 1) else 0) =
      (if M.color (u 0) (u 1) = fromBool c then M.weight (u 0) (u 1) else 0)
    cases M.color (u 0) (u 1) <;> cases c <;> rfl
  simp_rw [hp]
  rw [integral_selected_coordinates M.seedMeasure Fin.castSucc (Fin.castSucc_injective 2) g
    (measurable_of_countable _)]
  have hpair := (measurePreserving_piFinTwo (fun _ : Fin 2 => M.seedMeasure)).integral_comp' f
  change (∫ u, g u ∂_) = _
  calc
    _ = ∫ p, f p ∂M.seedMeasure.prod M.seedMeasure := hpair
    _ = ∫ x, ∫ y, f (x,y) ∂M.seedMeasure ∂M.seedMeasure := integral_prod f .of_finite
    _ = _ := by simp_rw [integral_seedMeasure]; rfl

/-- A fixed original finite counterexample sequence produces a finite,
symmetric feasible decorated sampler with the two one-tenth fee constraints.
All six-point centered fee tests of bounded coefficients then vanish there. -/
theorem sampler_of_counterexample (h : ¬ CoverJacobsonLowerBound) :
    ∃ n : ℕ, ∃ M : FiniteModel (Fin n),
      FeasibleDecoratedModel M.seedMeasure 1 M.sampler.color M.sampler.weight ∧
      (∀ c : Bool, (∫ v, edgeFee M.sampler c v ∂seedLaw M.seedMeasure FeeSlot) = 1/10) ∧
      ∀ (table : Certificate.Cost.Lookup) (coeff : Certificate.Cost.TestCoefficients),
        (∀ c, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(coeff i c : ℝ)| ≤ C) →
        (∫ u, Certificate.polynomialValue (fun p => M.sampler.weight (fullSeed u p))
          (Certificate.Cost.hostPolynomial table coeff 1 10 (hostMask M.sampler u))
          ∂seedLaw M.seedMeasure Slot) = 0 := by
  obtain ⟨n,M,hm⟩ := equal_tenth_model_of_counterexample h
  have hfee (c : Bool) := (M.sampler_edge_fee c).trans (hm _)
  refine ⟨n,M,M.sampler_feasible,hfee,fun table coeff hb => ?_⟩
  apply host_polynomial_integral_zero M.sampler table coeff 1 10 M.seedMeasure hb
  intro c
  rw [hfee]
  norm_num

end Jacobson.FiniteModel
