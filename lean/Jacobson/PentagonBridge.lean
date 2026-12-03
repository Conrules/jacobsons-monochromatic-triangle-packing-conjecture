import Jacobson.PentagonBootstrap
import Jacobson.PentagonMass
import Mathlib.Tactic

/-!
Bridge from five-class row-column comparison data to the exact scalar
iteration. The data are stated explicitly. Their production from a
near-minimal rooted decorated graph remains a separate obligation.
-/
namespace Jacobson.Pentagon

open scoped BigOperators

noncomputable section

theorem budget_with_larger_bad_charge (Q c b ε A : ℝ)
    (hQ : 0 ≤ Q) (hc : 0 < c) (hA : c ≤ A)
    (hbudget : Q+c*b ≤ ε) :
    Q+A*b ≤ (A/c)*ε := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).2
  have hp := mul_le_mul_of_nonneg_left hbudget (le_trans hc.le hA)
  have hd := mul_nonneg hQ (sub_nonneg.mpr hA)
  nlinarith

structure FiveClassComparisonData where
  a : Fin 5 → ℝ
  bad : ℝ
  error : ℝ
  minIndex : Fin 5
  kernel : Fin 5 → Fin 5 → ℝ
  rhs : Fin 5 → ℝ
  a_nonnegative : ∀ i, 0 ≤ a i
  bad_nonnegative : 0 ≤ bad
  error_nonnegative : 0 ≤ error
  mass : ∑ i, a i = 1-bad
  minimal : ∀ i, a minIndex ≤ a i
  error_budget :
    error+badCharge*bad ≤ residualBudget (∑ i, |a i-1/5|)
  column_estimate : ∀ m : ℝ, 0 ≤ m → (∀ i, m ≤ a i) →
    1/5-costGap-defectScale ≤
      a minIndex+(1-4*m)*rootWeightBound+bad+2*error+10*defectScale
  kernel_nonnegative : ∀ i j, 0 ≤ kernel i j
  kernel_symmetric : ∀ i j, kernel i j = kernel j i
  kernel_row_bound : ∀ m : ℝ, 0 < m → (∀ i, m ≤ a i) →
    ∀ i, (∑ j, kernel i j) ≤ rootWeightBound+30*defectScale+2*error/m
  class_equations : ∀ i,
    (a i-1/5)-(∑ j, kernel i j*((a i-1/5)-(a j-1/5))) = rhs i
  rhs_estimate : ∀ m : ℝ, 0 < m → (∀ i, m ≤ a i) →
    (∑ i, |rhs i|) ≤
      4*defectScale+5*costGap+15*defectScale*(∑ i, |a i-1/5|)+
      error+(5+5*defectScale)*bad+
      2*rowErrorCoefficient m*residualBudget (∑ i, |a i-1/5|)/m+
      rootTolerance/m+rootTolerance/2

namespace FiveClassComparisonData

def deviation (h : FiveClassComparisonData) : ℝ := ∑ i, |h.a i-1/5|

theorem deviation_nonnegative (h : FiveClassComparisonData) : 0 ≤ h.deviation :=
  Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem deviation_initial (h : FiveClassComparisonData) : h.deviation ≤ 2 := by
  calc
    h.deviation ≤ ∑ i, (h.a i+(1/5 : ℝ)) := by
      exact Finset.sum_le_sum (fun i _ =>
        (abs_le.mpr ⟨by linarith [h.a_nonnegative i], by linarith⟩))
    _ ≤ 2 := by
      rw [Finset.sum_add_distrib, h.mass]
      norm_num
      linarith [h.bad_nonnegative]

theorem error_le_budget (h : FiveClassComparisonData) :
    h.error ≤ residualBudget h.deviation := by
  have hc : 0 ≤ badCharge := by
    norm_num [badCharge, rootWeightBound, defectScale, rootTolerance]
  have hp := mul_nonneg hc h.bad_nonnegative
  have hbudget : h.error+badCharge*h.bad ≤ residualBudget h.deviation := h.error_budget
  linarith

theorem bad_le_budget (h : FiveClassComparisonData) :
    h.bad ≤ residualBudget h.deviation/badCharge := by
  apply (le_div_iff₀ (show (0 : ℝ) < badCharge by
    norm_num [badCharge, rootWeightBound, defectScale, rootTolerance])).2
  have hbudget : h.error+badCharge*h.bad ≤ residualBudget h.deviation := h.error_budget
  linarith [h.error_nonnegative]

def toScalar (h : FiveClassComparisonData) : ScalarBootstrapData where
  deviation := h.deviation
  minClass := h.a h.minIndex
  nonnegative := h.deviation_nonnegative
  initially_bounded := h.deviation_initial
  min_nonnegative := h.a_nonnegative _
  min_estimate := by
    intro m hm hmmin
    have hall : ∀ i, m ≤ h.a i := fun i => le_trans hmmin (h.minimal i)
    have hcol := h.column_estimate m hm hall
    have hQ := h.error_le_budget
    have hb := h.bad_le_budget
    norm_num [badCharge, rootWeightBound, defectScale, rootTolerance] at hcol hQ hb ⊢
    linarith
  min_from_deviation := by
    have hmin := five_class_min_from_deviation h.a h.bad h.mass h.minIndex
    have hb := h.bad_le_budget
    dsimp [deviation] at *
    linarith
  deviation_from_min := by
    intro m hm
    have hall : ∀ i, m ≤ h.a i := fun i => le_trans hm (h.minimal i)
    have hs : 5*m ≤ 1-h.bad := by
      have hsum : (∑ _i : Fin 5, m) ≤ ∑ i, h.a i :=
        Finset.sum_le_sum (fun i _ => hall i)
      simpa [h.mass] using hsum
    have hm' : m ≤ (1/5 : ℝ) := by linarith [h.bad_nonnegative]
    exact five_class_deviation_from_min h.a h.bad m h.mass h.bad_nonnegative hm' hall
  laplacian_estimate := by
    intro m hm hmmin
    have hall : ∀ i, m ≤ h.a i := fun i => le_trans hmmin (h.minimal i)
    have hR := h.rhs_estimate m hm hall
    have hL := laplacian_absorption h.kernel (fun i => h.a i-1/5) h.rhs
      (rootWeightBound+30*defectScale+2*h.error/m)
      (4*defectScale+5*costGap+15*defectScale*h.deviation+
        h.error+(5+5*defectScale)*h.bad+
        2*rowErrorCoefficient m*residualBudget h.deviation/m+
        rootTolerance/m+rootTolerance/2)
      h.kernel_nonnegative h.kernel_symmetric (h.kernel_row_bound m hm hall)
      h.class_equations hR
    have hQ := h.error_le_budget
    have hprod := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hQ hm.le) h.deviation_nonnegative
    have hweak :
        (1-2*(rootWeightBound+30*defectScale+
          2*residualBudget h.deviation/m))*h.deviation ≤
        (1-2*(rootWeightBound+30*defectScale+2*h.error/m))*h.deviation := by
      simp only [div_eq_mul_inv] at hprod ⊢
      nlinarith only [hprod]
    have hA := budget_with_larger_bad_charge h.error badCharge h.bad
      (residualBudget h.deviation) (5+5*defectScale) h.error_nonnegative
      (by norm_num [badCharge, rootWeightBound, defectScale, rootTolerance])
      (by norm_num [badCharge, rootWeightBound, defectScale, rootTolerance]) h.error_budget
    have hκ : (0 : ℝ) ≤ rootTolerance := by norm_num [rootTolerance]
    have he : 15*defectScale*h.deviation+rootTolerance/2 ≤
        3*residualBudget h.deviation := by
      dsimp [residualBudget]
      linarith
    unfold massErrorCoefficient
    dsimp only [deviation] at hL hweak hA he ⊢
    simp only [div_eq_mul_inv] at hL hweak hA he ⊢
    nlinarith only [hL,hweak,hA,he]

theorem quantitative_local_bounds (h : FiveClassComparisonData) :
    (h.deviation+residualBudget h.deviation/badCharge)/2 < (4/1000 : ℝ) ∧
      2*residualBudget h.deviation/replacementCharge < (57/1000000 : ℝ) :=
  scalar_bootstrap_local_bounds h.toScalar

end FiveClassComparisonData
end
end Jacobson.Pentagon
