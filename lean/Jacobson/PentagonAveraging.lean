import Mathlib.Tactic

/-! Finite positive averaging identities behind degree-corrected roots.
Good points are indexed by their five classes; the bad set is separate.
This module does not assume that those classes exhaust an arbitrary graph.
-/
namespace Jacobson.Pentagon

open scoped BigOperators

section

variable {ι : Type*} [Fintype ι]

theorem weighted_sum_sub (μ f g : ι → ℝ) :
    ∑ x, μ x*(f x-g x) = (∑ x, μ x*f x)-(∑ x, μ x*g x) := by
  simp [mul_sub, Finset.sum_sub_distrib]

theorem weighted_sum_const (μ : ι → ℝ) (c : ℝ) :
    ∑ x, μ x*c = (∑ x, μ x)*c := by rw [Finset.sum_mul]

theorem weighted_bound (μ f : ι → ℝ) (c : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, f x ≤ c) :
    ∑ x, μ x*f x ≤ (∑ x, μ x)*c := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (hμ x))

theorem weighted_lower_bound (μ f : ι → ℝ) (c : ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hf : ∀ x, c ≤ f x) :
    (∑ x, μ x)*c ≤ ∑ x, μ x*f x := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x) (hμ x))

end

/-- Expansion of the finite good-point defect. This is the discrete version
of integrating e(x), with the color class of x held fixed. -/
theorem mean_corrected_defect
    {ι : Type*} [Fintype ι]
    (μ : Fin 5 → ι → ℝ) (S u : Fin 5 → ι → ℝ)
    (rootU : Fin 5 → ℝ) (κ : ℝ) :
    (∑ i, ∑ x, μ i x*(S i x-1+5*(u i x-rootU i)+κ/2)) =
      (∑ i, ∑ x, μ i x*S i x) -
      (∑ i, ∑ x, μ i x) +
      5*(∑ i, ∑ x, μ i x*u i x) -
      5*(∑ i, (∑ x, μ i x)*rootU i) +
      κ/2*(∑ i, ∑ x, μ i x) := by
  simp_rw [show ∀ i x, μ i x*(S i x-1+5*(u i x-rootU i)+κ/2) =
    μ i x*S i x-μ i x+5*(μ i x*u i x)-5*(μ i x*rootU i)+κ/2*μ i x
    by intros; ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]

/-- This version keeps only the aggregated quantities. The exact sum
identities above instantiate hdef; the bad-point lower bound is supplied
pointwise by the partner matching lemma. -/
theorem mean_budget_from_decomposition
    (Q goodS badS goodU badU b t κ d W rootSum weightedRoot : ℝ)
    (hS : goodS+badS = 10*t+rootSum)
    (hU : goodU+badU = 0)
    (hdef : Q = goodS-(1-b)+5*goodU-5*weightedRoot+κ/2*(1-b))
    (hbadS : (2-W)*b ≤ badS)
    (hbadU : -d*b ≤ badU)
    (hb : 0 ≤ b) (hκ : 0 ≤ κ) :
    Q+(1-W-5*d)*b ≤
      10*t-1+rootSum-5*weightedRoot+κ/2 := by
  nlinarith

/-- Constant roots cancel because each reference class has mass 1/5. -/
theorem centered_root_covariance
    (a rootU : Fin 5 → ℝ) :
    (∑ i, rootU i)-5*(∑ i, a i*rootU i) =
      -5*(∑ i, (a i-1/5)*rootU i) := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Jacobson.Pentagon
