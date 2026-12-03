import Jacobson.PentagonDifference
import Mathlib.Tactic

/-! Change of variables from five-cycle difference constraints to the
three cross-edge corner inequalities of the biased allocation. -/
namespace Jacobson.Pentagon

open scoped BigOperators

theorem upper_proportion_corner
    (A B β v : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hupper : v ≤ β/(A*B)) :
    (A*v)*B ≤ β := by
  have h := (le_div_iff₀ (mul_pos hA hB)).mp hupper
  nlinarith

theorem lower_proportion_corner
    (A B β v : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hlower : 1/A-β/(A*B) ≤ v) :
    (1-A*v)*B ≤ β := by
  have hform : 1/A-β/(A*B) = (B-β)/(A*B) := by
    field_simp
    <;> ring
  rw [hform] at hlower
  have h := (div_le_iff₀ (mul_pos hA hB)).mp hlower
  nlinarith

theorem difference_proportion_corner
    (A A' β v v' : ℝ) (hA : 0 < A) (hA' : 0 < A')
    (hdifference : v-(β/(A*A')-1/A') ≤ v') :
    (A*v)*A'+(1-A'*v')*A ≤ β := by
  have hform : β/(A*A')-1/A' = (β-A)/(A*A') := by
    field_simp
    <;> ring
  rw [hform] at hdifference
  have hq : v-v' ≤ (β-A)/(A*A') := by linarith
  have h := (le_div_iff₀ (mul_pos hA hA')).mp hq
  nlinarith

theorem proportions_in_unit_interval
    (A Bprev Bnext β v : ℝ) (hA : 0 < A)
    (hBp : 1 ≤ Bprev) (hBn : 1 ≤ Bnext) (hβ : β < 1)
    (hlower : 1/A-β/(A*Bprev) ≤ v)
    (hupper : v ≤ β/(A*Bnext)) :
    0 < A*v ∧ A*v < 1 := by
  have hp : 0 < Bprev := by linarith
  have hn : 0 < Bnext := by linarith
  have hl := lower_proportion_corner A Bprev β v hA hp hlower
  have hu := upper_proportion_corner A Bnext β v hA hn hupper
  constructor
  · by_contra h
    have ht : A*v ≤ 0 := le_of_not_gt h
    have hm := mul_nonpos_of_nonpos_of_nonneg ht hp.le
    nlinarith
  · by_contra h
    have ht : 1 ≤ A*v := le_of_not_gt h
    have hm := mul_le_mul_of_nonneg_right ht hn.le
    nlinarith

/-- This theorem supplies proportions once the 26 path/cycle numerical
conditions have been checked. It applies to arbitrary real A and B. -/
theorem cyclic_proportions_from_paths
    (A B : Fin 5 → ℝ) (β : ℝ)
    (hA : ∀ i, 0 < A i) (hB : ∀ i, 1 ≤ B i) (hβ : β < 1)
    (hcycle : 0 ≤ ∑ i, (β/(A i*A (i+1))-1/A (i+1)))
    (hpaths : ∀ i : Fin 5, ∀ n : Fin 5,
      pathValue
        (fun j => 1/A j-β/(A j*B (j-1)))
        (fun j => β/(A j*A (j+1))-1/A (j+1)) i n.val ≤
          β/(A i*B (i+1))) :
    ∃ t : Fin 5 → ℝ, ∀ i,
      0 < t i ∧ t i < 1 ∧
      t i*B (i+1) ≤ β ∧ (1-t (i+1))*B i ≤ β ∧
      t i*A (i+1)+(1-t (i+1))*A i ≤ β := by
  obtain ⟨v,hv⟩ := five_cycle_difference_feasible
    (fun i => 1/A i-β/(A i*B (i-1)))
    (fun i => β/(A i*B (i+1)))
    (fun i => β/(A i*A (i+1))-1/A (i+1)) hcycle hpaths
  refine ⟨fun i => A i*v i, ?_⟩
  intro i
  have hunit := proportions_in_unit_interval (A i) (B (i-1)) (B (i+1))
    β (v i) (hA i) (hB (i-1)) (hB (i+1)) hβ (hv i).1 (hv i).2.1
  refine ⟨hunit.1,hunit.2,?_,?_,?_⟩
  · exact upper_proportion_corner (A i) (B (i+1)) β (v i)
      (hA i) (by linarith [hB (i+1)]) (hv i).2.1
  · have hlo := (hv (i+1)).1
    simp only [add_sub_cancel_right] at hlo
    exact lower_proportion_corner (A (i+1)) (B i) β (v (i+1))
      (hA (i+1)) (by linarith [hB i]) hlo
  · exact difference_proportion_corner (A i) (A (i+1)) β (v i) (v (i+1))
      (hA i) (hA (i+1)) (hv i).2.2

end Jacobson.Pentagon
