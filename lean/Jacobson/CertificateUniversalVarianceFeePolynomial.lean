import Jacobson.CertificateUniversalVarianceFeeCheck
import Jacobson.CertificateUniversalLowerSemantics

/-! The fee correction at the exact signed weights of the universal variance
certificate has zero value whenever both fees are one tenth. -/
namespace Jacobson.Certificate.UniversalVariance.SourceRows

open Orbits Local Sampling Relabeling MeasureTheory

private theorem bounded_lookup (L : List Int) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, |(L[i]?.getD 0 : ℝ)| ≤ B := by
  induction L with
  | nil => exact ⟨0,le_rfl,fun _ => by simp⟩
  | cons a L ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨|(a:ℝ)|+B,add_nonneg (abs_nonneg _) hB,fun i => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.getD_some]
      linarith only [hB]
    | succ j =>
      simp only [List.getElem?_cons_succ]
      linarith only [h j,abs_nonneg (a:ℝ)]

private theorem fee_coeff_bounded (c : Bool) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |(feeCoeff i c:ℝ)| ≤ B := by
  obtain ⟨B,hB,h⟩ := bounded_lookup feeSourceWeights
  refine ⟨B+B,add_nonneg hB hB,fun i => ?_⟩
  unfold feeCoeff
  rw [Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

theorem actual_fee_polynomial_zero {V : Type} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (M : FiniteModel V)
    (hFee : ∀ c, M.fee c = 1/10) :
    (UniversalLower.hostCatalogue.masks.map (fun m =>
      evaluateHostPolynomial (coordinateMoment (classMoment M.sampler M.seedMeasure)) m
        (Cost.hostPolynomial Cost.UniversalLower.table feeCoeff 1 10 m))).sum = 0 := by
  rw [UniversalLower.hostCatalogue.sum_representatives]
  apply Cost.UniversalLower.class_fee_total_zero_with feeCoeff 1 10 M.sampler_feasible
    _ UniversalLower.hostCatalogue.rep_valid fee_coeff_bounded _ .of_finite .of_finite
  intro c
  rw [M.sampler_edge_fee,hFee]
  norm_num

#print axioms actual_fee_polynomial_zero

end Jacobson.Certificate.UniversalVariance.SourceRows
