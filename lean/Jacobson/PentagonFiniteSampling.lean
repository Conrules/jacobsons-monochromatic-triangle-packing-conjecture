import Jacobson.PentagonMatchingAveraging
import Mathlib.Tactic

namespace Jacobson.Pentagon.FiniteSampling
open Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {J : Type*} [Fintype J] [DecidableEq J]
variable (P : J → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

def productWeight (μ : ∀ i, P i → ℝ) (x : ∀ i, P i) : ℝ := ∏ i, μ i (x i)

theorem productWeight_nonnegative (μ : ∀ i, P i → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (x : ∀ i, P i) : 0 ≤ productWeight P μ x :=
  Finset.prod_nonneg (fun i _ => hμ i (x i))

theorem productWeight_total (μ : ∀ i, P i → ℝ)
    (hμ : ∀ i, (∑ a, μ i a) = 1) : (∑ x, productWeight P μ x) = 1 := by
  rw [show (∑ x, productWeight P μ x) = ∏ i, ∑ a, μ i a from (Fintype.prod_sum μ).symm]
  simp [hμ]

theorem product_event_probability
    (μ : ∀ i, P i → ℝ) (event : ∀ i, P i → Prop)
    [∀ i a, Decidable (event i a)] :
    (∑ x : ∀ i, P i, if ∀ i, event i (x i) then productWeight P μ x else 0) =
      ∏ i, ∑ a, if event i a then μ i a else 0 := by
  classical
  have hp (x : ∀ i, P i) :
      (if ∀ i, event i (x i) then productWeight P μ x else 0) =
      ∏ i, if event i (x i) then μ i (x i) else 0 := by
    by_cases h : ∀ i, event i (x i)
    · simp [h,productWeight]
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [if_neg h]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_neg hi
  simp_rw [hp]
  exact (Fintype.prod_sum (fun i a => if event i a then μ i a else 0)).symm

theorem coordinate_marginal
    (μ : ∀ i, P i → ℝ) (hμ : ∀ i, (∑ a, μ i a) = 1)
    (i : J) (a : P i) :
    (∑ x : ∀ i, P i, if x i = a then productWeight P μ x else 0) = μ i a := by
  classical
  let event : ∀ j, P j → Prop := fun j b => j = i → HEq b a
  have hevent (x : ∀ i, P i) : (∀ j, event j (x j)) ↔ x i = a := by
    constructor
    · intro h
      exact eq_of_heq (h i rfl)
    · intro h j hji
      subst j
      exact heq_of_eq h
  have h := product_event_probability P μ event
  simp_rw [hevent] at h
  rw [h]
  rw [Finset.prod_eq_single i]
  · simp [event]
  · intro j _ hji
    simp [event,hji,hμ j]
  · simp

theorem prod_two_support (f : J → ℝ) (i j : J) (hij : i ≠ j)
    (hother : ∀ k, k ≠ i → k ≠ j → f k = 1) :
    (∏ k, f k) = f i*f j := by
  have h : (∏ k ∈ ({i,j} : Finset J), f k) = ∏ k, f k := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro k _ hk
    have hn : k ≠ i ∧ k ≠ j := by simpa using hk
    exact hother k hn.1 hn.2
  simpa [hij] using h.symm

theorem two_coordinate_marginal
    (μ : ∀ i, P i → ℝ) (hμ : ∀ i, (∑ a, μ i a) = 1)
    (i j : J) (hij : i ≠ j) (a : P i) (b : P j) :
    (∑ x : ∀ i, P i, if x i = a ∧ x j = b then productWeight P μ x else 0) =
      μ i a*μ j b := by
  classical
  let event : ∀ k, P k → Prop := fun k c => (k = i → HEq c a) ∧ (k = j → HEq c b)
  have hevent (x : ∀ i, P i) : (∀ k, event k (x k)) ↔ x i = a ∧ x j = b := by
    constructor
    · intro h
      exact ⟨eq_of_heq ((h i).1 rfl),eq_of_heq ((h j).2 rfl)⟩
    · rintro ⟨ha,hb⟩ k
      constructor
      · intro hki
        subst k
        exact heq_of_eq ha
      · intro hkj
        subst k
        exact heq_of_eq hb
  have h := product_event_probability P μ event
  simp_rw [hevent] at h
  rw [h,prod_two_support _ i j hij]
  · simp [event,hij,Ne.symm hij]
  · intro k hki hkj
    simp [event,hki,hkj,hμ k]

end
end Jacobson.Pentagon.FiniteSampling
