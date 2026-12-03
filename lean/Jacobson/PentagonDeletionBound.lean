import Mathlib.Tactic

namespace Jacobson.Pentagon
open scoped BigOperators

theorem finite_union_deleted_weight_bound
    {A B : Type*} [Fintype A] [Fintype B]
    (weight : A → ℝ) (good : B → A → Prop) [∀ b a, Decidable (good b a)]
    (M g : ℝ) (hM : 0 ≤ M) (hweight : ∀ a, 0 ≤ weight a)
    (hpoint : ∀ a, weight a ≤ M)
    (hcount : ∀ b, (∑ a, if good b a then (0 : ℝ) else 1) ≤ g) :
    (∑ a, if ∀ b, good b a then (0 : ℝ) else weight a) ≤
      (Fintype.card B : ℝ)*M*g := by
  classical
  have hsingle (a : A) :
      (if ∀ b, good b a then (0 : ℝ) else weight a) ≤
        ∑ b, if good b a then (0 : ℝ) else weight a := by
    by_cases ha : ∀ b, good b a
    · simp [ha]
    · obtain ⟨b,hb⟩ := not_forall.mp ha
      rw [if_neg ha]
      have hs := Finset.single_le_sum
        (s := (Finset.univ : Finset B))
        (f := fun b => if good b a then (0 : ℝ) else weight a)
        (fun b _ => by split_ifs <;> first | exact le_rfl | exact hweight a)
        (Finset.mem_univ b)
      simpa [hb] using hs
  calc
    _ ≤ ∑ a, ∑ b, if good b a then (0 : ℝ) else weight a :=
      Finset.sum_le_sum (fun a _ => hsingle a)
    _ = ∑ b, ∑ a, if good b a then (0 : ℝ) else weight a := Finset.sum_comm
    _ ≤ ∑ b, M*(∑ a, if good b a then (0 : ℝ) else 1) := by
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      by_cases h : good b a <;> simp [h,hpoint a]
    _ ≤ ∑ _b : B, M*g :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hcount b) hM)
    _ = _ := by simp; ring

end Jacobson.Pentagon
