import Jacobson.PentagonWordSampling
import Mathlib.Tactic

namespace Jacobson.Pentagon.FiniteSampling
open scoped BigOperators
noncomputable section
variable (P : Fin 5 → Type*) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

theorem two_coordinate_expectation
    (μ : ∀ i, P i → ℝ) (htotal : ∀ i, (∑ a, μ i a) = 1)
    (i j : Fin 5) (hij : i ≠ j) (f : P i → P j → ℝ) :
    (∑ x, productWeight P μ x*f (x i) (x j)) =
      ∑ a, ∑ b, (μ i a*μ j b)*f a b := by
  have h := finite_expectation_pushforward (productWeight P μ) (fun x => (x i,x j))
    (fun ab => μ i ab.1*μ j ab.2) (fun ab => f ab.1 ab.2)
    (fun ab => by
      rcases ab with ⟨a,b⟩
      simpa only [Prod.mk.injEq] using two_coordinate_marginal P μ htotal i j hij a b)
  simpa only [Fintype.sum_prod_type] using h

end
end Jacobson.Pentagon.FiniteSampling
