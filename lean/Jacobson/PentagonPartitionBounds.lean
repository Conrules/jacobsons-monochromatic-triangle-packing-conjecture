import Jacobson.PentagonBridge
import Jacobson.PentagonAlgebra
import Mathlib.Tactic

/-! Conversion of the scalar bootstrap into bounds on all five actual
part masses after assigning the bad points, and on the final wrong edges. -/
namespace Jacobson.Pentagon

open scoped BigOperators

namespace FiveClassComparisonData

theorem reassigned_part_mass_bound (h : FiveClassComparisonData)
    (added : Fin 5 → ℝ) (hadded : ∀ i, 0 ≤ added i)
    (htotal : ∑ i, added i = h.bad) (i : Fin 5) :
    |h.a i+added i-1/5| < (4/1000 : ℝ) := by
  have hcoord := coordinate_from_l1 (fun j => h.a j-(1/5 : ℝ)) h.bad
    (by
      rw [Finset.sum_sub_distrib, h.mass]
      norm_num
      <;> ring) i
  have hupper : added i ≤ h.bad := by
    have hsum := Finset.single_le_sum (fun j _ => hadded j) (Finset.mem_univ i)
    rw [htotal] at hsum
    exact hsum
  have hb := h.bad_le_budget
  have hlocal := (h.quantitative_local_bounds).1
  change -(h.deviation+h.bad)/2 ≤ h.a i-1/5 ∧
    h.a i-1/5 ≤ (h.deviation-h.bad)/2 at hcoord
  rw [abs_lt]
  constructor <;> linarith [hcoord.1,hcoord.2,hadded i]

theorem reassigned_parts_total (h : FiveClassComparisonData)
    (added : Fin 5 → ℝ) (htotal : ∑ i, added i = h.bad) :
    ∑ i, (h.a i+added i) = 1 := by
  rw [Finset.sum_add_distrib,h.mass,htotal]
  ring

theorem final_wrong_edge_bound (h : FiveClassComparisonData) (wrong : ℝ)
    (hwrong :
      wrong ≤ (4*residualBudget h.deviation-
        (3*badCharge-5*defectScale)*h.bad)/(2*replacementCharge) +
        (2/5)*h.bad*(1-h.bad)+h.bad^2/2) :
    wrong < (57/1000000 : ℝ) := by
  have hb1 : h.bad ≤ 1 := by
    have hs : (0 : ℝ) ≤ ∑ i, h.a i :=
      Finset.sum_nonneg (fun i _ => h.a_nonnegative i)
    rw [h.mass] at hs
    linarith
  have hpaid := reassignment_wrong_bound (residualBudget h.deviation) badCharge
    replacementCharge defectScale h.bad h.bad_nonnegative hb1
    (by norm_num [badCharge,replacementCharge,rootWeightBound,defectScale,rootTolerance])
    (by norm_num [badCharge,replacementCharge,rootWeightBound,defectScale,rootTolerance])
  exact lt_of_le_of_lt (hwrong.trans hpaid) (h.quantitative_local_bounds).2

end FiveClassComparisonData
end Jacobson.Pentagon
