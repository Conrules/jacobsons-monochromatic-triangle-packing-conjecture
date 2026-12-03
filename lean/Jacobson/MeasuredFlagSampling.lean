import Jacobson.FlagSampling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring

/-! Product-measure versions of the same-coloring cost and rooted flag laws. -/

namespace Jacobson.MeasuredFlagSampling

open MeasureTheory

/-- A centered fee on an independent edge block is orthogonal to every
integrable or bounded test on the other block. -/
theorem centered_fee_product_zero {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [IsProbabilityMeasure ν]
    (test : A → ℝ) (fee : B → ℝ) (num den : ℝ)
    (hInt : Integrable fee ν) (hfee : den * (∫ b, fee b ∂ν) = num) :
    (∫ p : A × B, (test p.1 * (den * fee p.2 - num)) ∂μ.prod ν) = 0 := by
  rw [integral_prod_mul test (fun b => den * fee b - num)]
  have hcenter : (∫ b, (den * fee b - num) ∂ν) = 0 := by
    rw [integral_sub (hInt.const_mul den) (integrable_const num), integral_const_mul, hfee]
    simp
  rw [hcenter, mul_zero]

/-- Conditional independent attachments yield a nonnegative rooted square.
The root measure and its multiplier can encode any fixed decorated root test. -/
theorem rooted_square_nonneg {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : A → Measure B) [∀ a, SFinite (ν a)]
    (test : A → B → ℝ) (factor : A → ℝ)
    (hn : ∀ᵐ a ∂μ, 0 ≤ factor a) :
    0 ≤ ∫ a, (factor a *
      (∫ p : B × B, (test a p.1 * test a p.2) ∂(ν a).prod (ν a))) ∂μ := by
  apply integral_nonneg_of_ae
  filter_upwards [hn] with a ha
  rw [integral_prod_mul]
  exact mul_nonneg ha (mul_self_nonneg _)

variable {I J K A : Type*} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace A]

/-- Regroup coordinates into two disjoint finite blocks. -/
def splitCoordinates (e : I ⊕ J ≃ K) :
    (K → A) ≃ᵐ (I → A) × (J → A) :=
  (MeasurableEquiv.piCongrLeft (fun _ => A) e).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => A))

omit [Fintype I] [Fintype J] [Fintype K] in
theorem splitCoordinates_fst (e : I ⊕ J ≃ K) (f : K → A) (i : I) :
    (splitCoordinates e f).1 i = f (e (.inl i)) := rfl

omit [Fintype I] [Fintype J] [Fintype K] in
theorem splitCoordinates_snd (e : I ⊕ J ≃ K) (f : K → A) (j : J) :
    (splitCoordinates e f).2 j = f (e (.inr j)) := rfl

theorem splitCoordinates_preserves (e : I ⊕ J ≃ K) (μ : Measure A) [SigmaFinite μ] :
    MeasurePreserving (splitCoordinates e)
      (Measure.pi fun _ : K => μ)
      ((Measure.pi fun _ : I => μ).prod (Measure.pi fun _ : J => μ)) :=
  (measurePreserving_piCongrLeft (α := fun _ => A) (fun _ => μ) e).symm.trans
    (measurePreserving_sumPiEquivProdPi (fun _ => μ))

/-- The cost row for genuinely disjoint coordinate blocks in one i.i.d. sample. -/
theorem centered_fee_disjoint_coordinates (e : I ⊕ J ≃ K)
    (μ : Measure A) [IsProbabilityMeasure μ]
    (test : (I → A) → ℝ) (fee : (J → A) → ℝ) (num den : ℝ)
    (hInt : Integrable fee (Measure.pi fun _ : J => μ))
    (hfee : den * (∫ b, fee b ∂(Measure.pi fun _ : J => μ)) = num) :
    (∫ u : K → A, (test (fun i => u (e (.inl i))) *
      (den * fee (fun j => u (e (.inr j))) - num)) ∂(Measure.pi fun _ : K => μ)) = 0 := by
  have hsplit := splitCoordinates_preserves e μ
  have hfactor := hsplit.integral_comp' (fun p =>
    test p.1 * (den * fee p.2 - num))
  have h₁ (u : K → A) : (splitCoordinates e u).1 = fun i => u (e (.inl i)) :=
    funext (splitCoordinates_fst e u)
  have h₂ (u : K → A) : (splitCoordinates e u).2 = fun j => u (e (.inr j)) :=
    funext (splitCoordinates_snd e u)
  simpa only [Function.comp_apply, h₁, h₂] using
    hfactor.trans (centered_fee_product_zero (Measure.pi fun _ : I => μ)
      (Measure.pi fun _ : J => μ) test fee num den hInt hfee)

/-- Integrating out independent unused draws leaves a test unchanged. -/
theorem ignore_independent_block {B : Type*} [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [IsProbabilityMeasure ν]
    (test : A → ℝ) :
    (∫ p : A × B, test p.1 ∂μ.prod ν) = ∫ a, test a ∂μ := by
  simpa using integral_prod_mul (μ := μ) (ν := ν) test (fun _ => (1 : ℝ))

end Jacobson.MeasuredFlagSampling

