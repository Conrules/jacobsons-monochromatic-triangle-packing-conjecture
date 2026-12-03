import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Independent extensions and weighted Gram rows.

The rank-one expansion follows the weighted flag library's
GraphPaper/FGST/Chapter3/FlagGluing.lean (gramExpansion and
gramMatrix_nonneg), expressed here over finite types and real weights.
-/

namespace Jacobson.FlagSampling

open Finset
open scoped BigOperators

def expect {A : Type*} [Fintype A] (μ : A → ℝ) (f : A → ℝ) : ℝ :=
  ∑ a, μ a * f a

theorem expect_nonneg {A : Type*} [Fintype A] {μ f : A → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hf : ∀ a, 0 ≤ f a) : 0 ≤ expect μ f :=
  sum_nonneg fun a _ => mul_nonneg (hμ a) (hf a)

theorem expect_mono {A : Type*} [Fintype A] {μ f g : A → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hfg : ∀ a, f a ≤ g a) : expect μ f ≤ expect μ g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hfg a) (hμ a)

theorem expect_linear {A : Type*} [Fintype A] (μ f g : A → ℝ) (a b : ℝ) :
    expect μ (fun x => a * f x + b * g x) = a * expect μ f + b * expect μ g := by
  unfold expect
  simp_rw [mul_add,
    show ∀ k s t : ℝ, k * (s * t) = s * (k * t) by intro k s t; ring]
  rw [sum_add_distrib, mul_sum, mul_sum]

def productWeight {A B : Type*} (μ : A → ℝ) (ν : B → ℝ) (p : A × B) : ℝ :=
  μ p.1 * ν p.2

theorem expect_product {A B : Type*} [Fintype A] [Fintype B]
    (μ f : A → ℝ) (ν g : B → ℝ) :
    expect (productWeight μ ν) (fun p => f p.1 * g p.2) =
      expect μ f * expect ν g := by
  unfold expect productWeight
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- The extra cost edge is independently sampled in the fixed probability law.
This holds separately for each color even when the test flag has a weight marker. -/
theorem same_coloring_cost_row {A B : Type*} [Fintype A] [Fintype B]
    (μ flag : A → ℝ) (ν fee : B → ℝ) (c : ℝ)
    (hfee : expect ν fee = c) :
    expect (productWeight μ ν) (fun p => flag p.1 * fee p.2) = c * expect μ flag := by
  rw [expect_product, hfee, mul_comm]

/-- Two draws with the same root, each with the given conditional law. -/
def glue {A B : Type*} [Fintype A] [Fintype B] (μ : A → ℝ) (ν : A → B → ℝ)
    (f g : A → B → ℝ) : ℝ :=
  expect μ fun a =>
    expect (productWeight (ν a) (ν a)) (fun p => f a p.1 * g a p.2)

theorem glue_eq_gram {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (ν : A → B → ℝ) (f g : A → B → ℝ) :
    glue μ ν f g = expect μ (fun a => expect (ν a) (f a) * expect (ν a) (g a)) := by
  unfold glue
  simp_rw [expect_product]

/-- Any signed linear combination of test flags has a nonnegative square after
gluing. The root multiplier may depend on the full decorated root. -/
theorem rooted_flag_square_nonneg {A B : Type*} [Fintype A] [Fintype B]
    (μ r : A → ℝ) (ν : A → B → ℝ) (f : A → B → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hr : ∀ a, 0 ≤ r a) :
    0 ≤ glue (fun a => μ a * r a) ν f f := by
  rw [glue_eq_gram]
  exact expect_nonneg (fun a => mul_nonneg (hμ a) (hr a)) (fun a => mul_self_nonneg _)

/-- Entrywise Gram expansion for coefficient vectors, adapted to Finset indexing. -/
theorem rooted_gram_matrix_nonneg {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]
    (μ : A → ℝ) (ν : A → B → ℝ) (flags : I → A → B → ℝ) (v : I → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) :
    0 ≤ ∑ i, ∑ j, v i * v j * glue μ ν (flags i) (flags j) := by
  let e (i : I) (a : A) := expect (ν a) (flags i a)
  have hswap :
      (∑ i, ∑ j, v i * v j * glue μ ν (flags i) (flags j)) =
        expect μ (fun a => (∑ i, v i * e i a) * (∑ i, v i * e i a)) := by
    unfold expect
    simp_rw [glue_eq_gram, expect]
    have entry (i j : I) :
        v i * v j * (∑ a, μ a * ((∑ b, ν a b * flags i a b) *
          (∑ b, ν a b * flags j a b))) = ∑ a, μ a * ((v i * e i a) * (v j * e j a)) := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by dsimp [e, expect]; ring
    simp_rw [entry]
    rw [show (∑ i : I, ∑ j : I, ∑ a : A, μ a * ((v i * e i a) * (v j * e j a))) =
      ∑ a : A, ∑ i : I, ∑ j : I, μ a * ((v i * e i a) * (v j * e j a)) by
        simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset A))]]
    apply sum_congr rfl
    intro a _
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
  rw [hswap]
  exact expect_nonneg hμ (fun a => mul_self_nonneg _)

end Jacobson.FlagSampling


