import Jacobson.CertificateCostData
import Jacobson.CertificateSampling

/-! The signed multipliers from the universal lower-bound certificate evaluated
under one decorated sampling law. -/

namespace Jacobson.Certificate.Cost.UniversalLower

open Jacobson.Certificate.Sampling MeasureTheory

private theorem bounded_lookup (xs : List Int) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i : Nat, |(xs[i]?.getD 0 : ℝ)| ≤ b := by
  induction xs with
  | nil => exact ⟨0, le_rfl, fun _ => by simp⟩
  | cons a xs ih =>
      obtain ⟨b, hb, h⟩ := ih
      refine ⟨|(a : ℝ)| + b, add_nonneg (abs_nonneg _) hb, ?_⟩
      intro i
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,Option.getD_some]
          linarith
      | succ i =>
          simp only [List.getElem?_cons_succ]
          linarith only [h i, abs_nonneg (a:ℝ)]

theorem signedWeight_bounded (c : Bool) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i, |(signedWeight i c : ℝ)| ≤ b := by
  obtain ⟨b,hb,h⟩ := bounded_lookup sourceWeights
  refine ⟨b+b, add_nonneg hb hb, fun i => ?_⟩
  unfold signedWeight
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

/-- All fifteen disjoint-edge contributions with the actual signed weights
of certificate_blend_repaired.json have total expectation zero. -/
theorem signed_fee_total_zero {Ω : Type*} [MeasurableSpace Ω]
    (K : DecoratedSampler Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : ∀ c, (∫ v, edgeFee K c v ∂(Measure.pi fun _ : FeeSlot => μ)) =
      (19999651 : ℝ) / 200000000) :
    (∫ u, polynomialValue (fun p => K.weight (fullSeed u p))
      (hostPolynomial table signedWeight numerator denominator (hostMask K u))
      ∂(Measure.pi fun _ : Slot => μ)) = 0 := by
  apply host_polynomial_integral_zero K table signedWeight numerator denominator μ signedWeight_bounded
  intro c
  rw [h]
  norm_num [numerator,denominator]

/-- For a sample whose labels give a catalog representative, the integer
coefficient vector in that row has exactly the reconstructed sample value. -/
theorem catalog_row_at_sample {Ω : Type*} [MeasurableSpace Ω] (K : DecoratedSampler Ω)
    (u : Slot → Ω) (r : RawCostHost) (hr : r ∈ rows) (hm : hostMask K u = r.mask) :
    polynomialValue (fun p => K.weight (fullSeed u p)) r.polynomial =
      polynomialValue (fun p => K.weight (fullSeed u p))
        (hostPolynomial table signedWeight numerator denominator (hostMask K u)) := by
  rw [hm]
  exact verified_fee_polynomial r hr _

end Jacobson.Certificate.Cost.UniversalLower
