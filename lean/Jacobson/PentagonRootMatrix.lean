import Jacobson.PentagonMass
import Mathlib.Tactic

namespace Jacobson.Pentagon
open scoped BigOperators
noncomputable section

theorem skew_row_l1_le {I : Type*} [Fintype I]
    (a : I → ℝ) (p : I → I → ℝ) (m E : ℝ) (hm : 0 < m)
    (ha : ∀ i, m ≤ a i)
    (hpair : (∑ i, ∑ j, a i*a j*|p j i-p i j|) ≤ 2*E) :
    (∑ i, |∑ j, (a i+a j)*(p j i-p i j)/2|) ≤ 2*E/m := by
  have hpos (i : I) : 0 ≤ a i := hm.le.trans (ha i)
  have hcoef (i j : I) : (a i+a j)/2 ≤ a i*a j/m := by
    apply (le_div_iff₀ hm).2
    have h₁ := mul_le_mul_of_nonneg_right (ha i) (hpos j)
    have h₂ := mul_le_mul_of_nonneg_right (ha j) (hpos i)
    nlinarith only [h₁,h₂]
  calc
    _ ≤ ∑ i, ∑ j, |(a i+a j)*(p j i-p i j)/2| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, a i*a j*|p j i-p i j|/m := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hh := mul_le_mul_of_nonneg_right (hcoef i j) (abs_nonneg (p j i-p i j))
      have heq : |(a i+a j)*(p j i-p i j)/2| = ((a i+a j)/2)*|p j i-p i j| := by
        rw [abs_div,abs_mul,abs_of_nonneg (add_nonneg (hpos i) (hpos j))]
        norm_num <;> ring
      rw [heq]
      simpa only [div_mul_eq_mul_div] using hh
    _ = (∑ i, ∑ j, a i*a j*|p j i-p i j|)/m := by simp_rw [← Finset.sum_div]
    _ ≤ 2*E/m := div_le_div_of_nonneg_right hpair hm.le

end
end Jacobson.Pentagon
