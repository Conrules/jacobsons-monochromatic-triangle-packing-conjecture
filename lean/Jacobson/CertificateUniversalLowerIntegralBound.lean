import Jacobson.CertificateUniversalLowerBound
import Jacobson.UniformRounding

namespace Jacobson.Certificate.UniversalLower

open CertificateAlternative

theorem integral_lower_of_values (hroot : RootedValuesMatch) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
      ∃ c : Color, ∃ P : Finset (Triangle (Fin n)),
        IsPacking χ c P ∧ (target/2-ε)*(n:ℝ)^2 ≤ (P.card:ℝ) := by
  exact Rounding.integral_lower_of_finite_fractional _ (finite_fractional_lower_of_values hroot)


theorem integral_lower_of_checked (hroot : RootedCoefficientsMatch) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
      ∃ c : Color, ∃ P : Finset (Triangle (Fin n)),
        IsPacking χ c P ∧ (target/2-ε)*(n:ℝ)^2 ≤ (P.card:ℝ) :=
  integral_lower_of_values hroot.valuesMatch

end Jacobson.Certificate.UniversalLower
