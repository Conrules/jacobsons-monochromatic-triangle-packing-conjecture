import Jacobson.CertificateUniversalLowerSemantics

/-! A finite signed fee listing integrates to zero on a balanced model. -/
namespace Jacobson.Certificate

open Orbits Local Sampling Relabeling MeasureTheory

def signedFeeCoefficient (weights : List Int) : Cost.TestCoefficients := fun t c =>
  let i := 2*t+if c then 1 else 0
  weights[i]?.getD 0 - weights[i+78]?.getD 0

private theorem bounded_lookup (L : List Int) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, |(L[i]?.getD 0 : ℝ)| ≤ B := by
  induction L with
  | nil => exact ⟨0, le_rfl, fun _ => by simp⟩
  | cons a L ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨|(a:ℝ)|+B, add_nonneg (abs_nonneg _) hB, fun i => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some]
      linarith only [hB]
    | succ i =>
      simp only [List.getElem?_cons_succ]
      linarith only [h i, abs_nonneg (a:ℝ)]

private theorem signedFeeCoefficient_bounded (L : List Int) (c : Bool) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |(signedFeeCoefficient L i c : ℝ)| ≤ B := by
  obtain ⟨B, hB, h⟩ := bounded_lookup L
  refine ⟨B+B, add_nonneg hB hB, fun i => ?_⟩
  unfold signedFeeCoefficient
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

theorem actual_signed_fee_zero {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (L : List Int)
    (M : FiniteModel V) (hFee : ∀ c, M.fee c = 1/10) :
    (UniversalLower.hostCatalogue.masks.map (fun m =>
      evaluateHostPolynomial (coordinateMoment (classMoment M.sampler M.seedMeasure)) m
        (Cost.hostPolynomial Cost.UniversalLower.table (signedFeeCoefficient L) 1 10 m))).sum = 0 := by
  rw [UniversalLower.hostCatalogue.sum_representatives]
  apply Cost.UniversalLower.class_fee_total_zero_with (signedFeeCoefficient L) 1 10
    M.sampler_feasible _ UniversalLower.hostCatalogue.rep_valid
    (signedFeeCoefficient_bounded L) _ .of_finite .of_finite
  intro c
  rw [M.sampler_edge_fee, hFee]
  norm_num

end Jacobson.Certificate

