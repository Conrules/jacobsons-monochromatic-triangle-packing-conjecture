import Jacobson.Statement
import Mathlib.Tactic

/-! Turning indexed auxiliary-point constructions into actual fractional
packings. Indices may represent the same triangle multiple times. -/
namespace Jacobson.Pentagon

open scoped BigOperators

noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def transportedWeights (triangle : I → Triangle V) (mass : I → ℝ) (t : Triangle V) : ℝ :=
  ∑ i, if triangle i = t then mass i else 0

theorem transported_mass (triangle : I → Triangle V) (mass : I → ℝ) :
    packingMass (transportedWeights triangle mass) = ∑ i, mass i := by
  classical
  unfold packingMass transportedWeights
  rw [Finset.sum_comm]
  simp

theorem transported_edge_load (triangle : I → Triangle V) (mass : I → ℝ) (e : Edge V) :
    (∑ t ∈ edgeTriangles e, transportedWeights triangle mass t) =
      ∑ i, if Incident e (triangle i) then mass i else 0 := by
  classical
  unfold transportedWeights
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

theorem transported_fractional_packing
    (χ : Coloring V) (c : Color)
    (triangle : I → Triangle V) (mass : I → ℝ)
    (hpos : ∀ i, 0 ≤ mass i)
    (hmono : ∀ i, 0 < mass i → Monochromatic χ c (triangle i))
    (hcapacity : ∀ e : Edge V, (∑ i, if Incident e (triangle i) then mass i else 0) ≤ 1) :
    IsFractionalPacking χ c (transportedWeights triangle mass) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp_all)
  · intro t ht
    by_contra hn
    have hz : transportedWeights triangle mass t = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · have hi0 : ¬ 0 < mass i := by
          intro hp
          exact hn (hi ▸ hmono i hp)
        exact le_antisymm (le_of_not_gt hi0) (hpos i)
      · rfl
    linarith
  · intro e
    rw [transported_edge_load]
    exact hcapacity e

/-- Once each internal edge's family has total mass one, its entire
contribution is exactly the internal-edge count. -/
theorem indexed_internal_edge_total
    {E A : Type*} [Fintype E] [Fintype A]
    (weight : E → A → ℝ) (hnormalized : ∀ e, ∑ a, weight e a = 1) :
    (∑ e, ∑ a, weight e a) = (Fintype.card E : ℝ) := by
  simp_rw [hnormalized]
  simp

end
end Jacobson.Pentagon
