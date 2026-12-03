import Jacobson.PentagonFinite
import Mathlib.Tactic

/-! A bad point can be assigned to one of the five classes at wrong-edge
cost at most two fifths of its total adjacency mass to the good points. -/
namespace Jacobson.Pentagon

open scoped BigOperators

def wrongAssignmentCount (i : Vertex) (color : Bool) (j : Vertex) : ℕ :=
  if j = i then 0 else if color = red j i then 0 else 1

theorem wrong_assignment_sum :
    ∀ i : Vertex, ∀ color : Bool, (∑ j : Vertex, wrongAssignmentCount i color j) = 2 := by
  decide

noncomputable section

def reassignmentCost {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (classOf : Y → Vertex) (edgeColor : Y → Bool) (j : Vertex) : ℝ :=
  ∑ y, μ y*(wrongAssignmentCount (classOf y) (edgeColor y) j : ℝ)

theorem total_reassignment_cost {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (classOf : Y → Vertex) (edgeColor : Y → Bool) :
    (∑ j, reassignmentCost μ classOf edgeColor j) = 2*(∑ y, μ y) := by
  unfold reassignmentCost
  rw [Finset.sum_comm]
  calc
    (∑ y, ∑ j, μ y*(wrongAssignmentCount (classOf y) (edgeColor y) j : ℝ)) =
        ∑ y, μ y*2 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum]
      have hs : (∑ j, (wrongAssignmentCount (classOf y) (edgeColor y) j : ℝ)) = 2 := by
        exact_mod_cast wrong_assignment_sum (classOf y) (edgeColor y)
      rw [hs]
    _ = 2*(∑ y, μ y) := by rw [← Finset.sum_mul]; ring

theorem exists_reassignment_cost_le {Y : Type*} [Fintype Y]
    (μ : Y → ℝ) (classOf : Y → Vertex) (edgeColor : Y → Bool) :
    ∃ j : Vertex, reassignmentCost μ classOf edgeColor j ≤ (2/5)*(∑ y, μ y) := by
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (Finset.univ : Finset Vertex)
    (reassignmentCost μ classOf edgeColor) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  have hs : (∑ _k : Vertex, reassignmentCost μ classOf edgeColor j) ≤
      ∑ k : Vertex, reassignmentCost μ classOf edgeColor k :=
    Finset.sum_le_sum (fun k hk => hmin k hk)
  norm_num at hs
  rw [total_reassignment_cost] at hs
  linarith

end
end Jacobson.Pentagon
