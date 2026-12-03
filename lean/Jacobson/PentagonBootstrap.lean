import Mathlib.Tactic

/-!
The quantitative ordered-field part of the degree-corrected C5 proof.
The structural and measure-theoretic derivation of these hypotheses is a
separate obligation. This module states that obligation explicitly.
-/
namespace Jacobson.Pentagon

noncomputable section

def defectScale : ℝ := 728 / 1000000
def rootTolerance : ℝ := 1 / 1000000000000
def costGap : ℝ := 1/5 - 2 * (49999120147 / 500000000000)
def rootWeightBound : ℝ := 53/1000 + 100 * defectScale + rootTolerance
def badCharge : ℝ := 1 - rootWeightBound - 5 * defectScale
def replacementCharge : ℝ := 1 - rootWeightBound - 30 * defectScale
def residualBudget (M : ℝ) : ℝ := 5 * defectScale * M + rootTolerance / 2
def rowErrorCoefficient (m : ℝ) : ℝ := 4 / replacementCharge + 2 * (1-m)
def massErrorCoefficient (m : ℝ) : ℝ :=
  3 + (5 + 5 * defectScale) / badCharge + 2 * rowErrorCoefficient m / m

/-- The scalar inequalities derived from near-minimal roots, conditional
replacement, and the five-class row-column comparison in the paper. -/
structure ScalarBootstrapData where
  deviation : ℝ
  minClass : ℝ
  nonnegative : 0 ≤ deviation
  initially_bounded : deviation ≤ 2
  min_nonnegative : 0 ≤ minClass
  min_estimate : ∀ m : ℝ, 0 ≤ m → m ≤ minClass →
    1/5 - costGap - 11 * defectScale - (1-4*m) * rootWeightBound -
      (2 + 1 / badCharge) * residualBudget deviation ≤ minClass
  min_from_deviation :
    1/5 - (deviation + residualBudget deviation / badCharge)/2 ≤ minClass
  deviation_from_min : ∀ m : ℝ, m ≤ minClass → deviation ≤ 2 - 10*m
  laplacian_estimate : ∀ m : ℝ, 0 < m → m ≤ minClass →
    (1 - 2 * (rootWeightBound + 30 * defectScale +
      2 * residualBudget deviation / m)) * deviation ≤
        4 * defectScale + 5 * costGap +
          massErrorCoefficient m * residualBudget deviation + rootTolerance / m

theorem scalar_bootstrap (h : ScalarBootstrapData) :
    h.deviation ≤ (6670680 / 1000000000 : ℝ) := by
  have hnonneg := h.nonnegative
  have hm0 : (0 : ℝ) ≤ h.minClass := h.min_nonnegative
  have hM0 : h.deviation ≤ (2 : ℝ) := h.initially_bounded

  have hm1 : (43266047 / 1000000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_estimate 0 (by norm_num) hm0
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM0]
  have hM1a : h.deviation ≤ (156733953 / 100000000 : ℝ) := by
    have hz := h.deviation_from_min (43266047 / 1000000000 : ℝ) hm1
    linarith [hM0]
  have hm2 : (69996337 / 1000000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_estimate (43266047 / 1000000000 : ℝ) (by norm_num) hm1
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM1a]
  have hM2a : h.deviation ≤ (130003663 / 100000000 : ℝ) := by
    have hz := h.deviation_from_min (69996337 / 1000000000 : ℝ) hm2
    linarith [hM1a]
  have hm3 : (17302127 / 200000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_estimate (69996337 / 1000000000 : ℝ) (by norm_num) hm2
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM2a]
  have hM3a : h.deviation ≤ (22697873 / 20000000 : ℝ) := by
    have hz := h.deviation_from_min (17302127 / 200000000 : ℝ) hm3
    linarith [hM2a]
  have hm4 : (9671337 / 100000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_estimate (17302127 / 200000000 : ℝ) (by norm_num) hm3
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM3a]
  have hM4a : h.deviation ≤ (10328663 / 10000000 : ℝ) := by
    have hz := h.deviation_from_min (9671337 / 100000000 : ℝ) hm4
    linarith [hM3a]
  have hM4b : h.deviation ≤ (52044457 / 500000000 : ℝ) := by
    have hz := h.laplacian_estimate (9671337 / 100000000 : ℝ) (by norm_num) hm4
    have he : residualBudget h.deviation ≤ (1503853333 / 400000000000 : ℝ) := by
      dsimp [residualBudget, defectScale, rootTolerance]
      linarith [hM4a]
    have hp := mul_le_mul_of_nonneg_right he hnonneg
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz hp
    nlinarith
  have hm5 : (147737933 / 1000000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_from_deviation
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM4b]
  have hM5a : h.deviation ≤ (52044457 / 500000000 : ℝ) := by
    have hz := h.deviation_from_min (147737933 / 1000000000 : ℝ) hm5
    linarith [hM4b]
  have hM5b : h.deviation ≤ (8433397 / 1000000000 : ℝ) := by
    have hz := h.laplacian_estimate (147737933 / 1000000000 : ℝ) (by norm_num) hm5
    have he : residualBudget h.deviation ≤ (18944182373 / 50000000000000 : ℝ) := by
      dsimp [residualBudget, defectScale, rootTolerance]
      linarith [hM5a]
    have hp := mul_le_mul_of_nonneg_right he hnonneg
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz hp
    nlinarith
  have hm6 : (19576567 / 100000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_from_deviation
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM5b]
  have hM6a : h.deviation ≤ (8433397 / 1000000000 : ℝ) := by
    have hz := h.deviation_from_min (19576567 / 100000000 : ℝ) hm6
    linarith [hM5b]
  have hM6b : h.deviation ≤ (3344883 / 500000000 : ℝ) := by
    have hz := h.laplacian_estimate (19576567 / 100000000 : ℝ) (by norm_num) hm6
    have he : residualBudget h.deviation ≤ (1534878279 / 50000000000000 : ℝ) := by
      dsimp [residualBudget, defectScale, rootTolerance]
      linarith [hM6a]
    have hp := mul_le_mul_of_nonneg_right he hnonneg
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz hp
    nlinarith
  have hm7 : (196641131 / 1000000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_from_deviation
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM6b]
  have hM7a : h.deviation ≤ (3344883 / 500000000 : ℝ) := by
    have hz := h.deviation_from_min (196641131 / 1000000000 : ℝ) hm7
    linarith [hM6b]
  have hM7b : h.deviation ≤ (3335439 / 500000000 : ℝ) := by
    have hz := h.laplacian_estimate (196641131 / 1000000000 : ℝ) (by norm_num) hm7
    have he : residualBudget h.deviation ≤ (1217537437 / 50000000000000 : ℝ) := by
      dsimp [residualBudget, defectScale, rootTolerance]
      linarith [hM7a]
    have hp := mul_le_mul_of_nonneg_right he hnonneg
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz hp
    nlinarith
  have hm8 : (98325307 / 500000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_from_deviation
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM7b]
  have hM8a : h.deviation ≤ (3335439 / 500000000 : ℝ) := by
    have hz := h.deviation_from_min (98325307 / 500000000 : ℝ) hm8
    linarith [hM7b]
  have hM8b : h.deviation ≤ (266827 / 40000000 : ℝ) := by
    have hz := h.laplacian_estimate (98325307 / 500000000 : ℝ) (by norm_num) hm8
    have he : residualBudget h.deviation ≤ (1214099821 / 50000000000000 : ℝ) := by
      dsimp [residualBudget, defectScale, rootTolerance]
      linarith [hM8a]
    have hp := mul_le_mul_of_nonneg_right he hnonneg
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz hp
    nlinarith
  have hm9 : (49162679 / 250000000 : ℝ) ≤ h.minClass := by
    have hz := h.min_from_deviation
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz
    linarith [hM8b]
  have hM9a : h.deviation ≤ (266827 / 40000000 : ℝ) := by
    have hz := h.deviation_from_min (49162679 / 250000000 : ℝ) hm9
    linarith [hM8b]
  have hM9b : h.deviation ≤ (416917 / 62500000 : ℝ) := by
    have hz := h.laplacian_estimate (49162679 / 250000000 : ℝ) (by norm_num) hm9
    have he : residualBudget h.deviation ≤ (9712503 / 400000000000 : ℝ) := by
      dsimp [residualBudget, defectScale, rootTolerance]
      linarith [hM9a]
    have hp := mul_le_mul_of_nonneg_right he hnonneg
    norm_num [defectScale, rootTolerance, costGap, rootWeightBound, badCharge, replacementCharge, residualBudget, rowErrorCoefficient, massErrorCoefficient] at hz hp
    nlinarith
  linarith [hM9b]


theorem scalar_bootstrap_local_bounds (h : ScalarBootstrapData) :
    (h.deviation + residualBudget h.deviation / badCharge) / 2 < (4/1000 : ℝ) ∧
      2 * residualBudget h.deviation / replacementCharge < (57/1000000 : ℝ) := by
  have hb := scalar_bootstrap h
  constructor <;>
    norm_num [residualBudget, badCharge, replacementCharge, rootWeightBound,
      defectScale, rootTolerance] <;> linarith

theorem multiplier_threshold_identity :
    (1 / (2 + 10 * defectScale) : ℝ) = 12500 / 25091 := by
  norm_num [defectScale]

theorem multiplier_intervals_overlap :
    (12500 / 25091 : ℝ) < 2491 / 5000 := by norm_num

end

end Jacobson.Pentagon
