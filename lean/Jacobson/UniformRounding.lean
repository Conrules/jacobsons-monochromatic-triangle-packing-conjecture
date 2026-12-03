import Jacobson.RoundingReduction
import Jacobson.GoodmanLower
import AlonKimAnalysis.KahnVerified

/-! The uniform triangle rounding theorem and its Jacobson consequences. -/
namespace Jacobson.Rounding

/-- Uniform triangle rounding from the verified rank-three hypergraph
coloring theorem. The size threshold depends only on the desired error. -/
theorem uniformTriangleRounding : UniformTriangleRounding :=
  uniformTriangleRounding_of_kahn (AlonKim.Analysis.kahn (k := 3) (by decide))

/-- Once the sharp fractional bound is proved, the original integer
conjecture follows with no remaining rounding input. -/
theorem asymptotic_of_cover_lower (bound : CoverJacobsonLowerBound) : JacobsonAsymptotic :=
  jacobson_asymptotic_of_cover_lower_and_rounding bound uniformTriangleRounding

theorem asymptotic_iff_fractional : JacobsonAsymptotic ↔ FractionalJacobsonLowerBound :=
  ⟨fun h => fractionalLower_of_integralLower h.1,
    fun h => ⟨integralLower_of_fractionalLower uniformTriangleRounding h, jacobson_upper_bound⟩⟩

/-- Transfer a finite linear-error fractional bound to actual monochromatic
edge-disjoint triangles with a uniform asymptotic error. -/
theorem integral_lower_of_finite_fractional (a : ℝ)
    (fractional : ∀ {n : ℕ}, 0 < n → ∀ χ : Coloring (Fin n),
      ∃ c : Color, ∃ x : Triangle (Fin n) → ℝ, IsFractionalPacking χ c x ∧
        a*(n:ℝ)^2 - n/2 ≤ packingMass x) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
      ∃ c : Color, ∃ P : Finset (Triangle (Fin n)),
        IsPacking χ c P ∧ (a-ε)*(n:ℝ)^2 ≤ (P.card:ℝ) := by
  intro ε hε
  obtain ⟨N,hN⟩ := uniformTriangleRounding (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  refine ⟨max M N,?_⟩
  intro n hn χ
  have hnr : 1/ε < (n:ℝ) := hM.trans_le (by exact_mod_cast ((le_max_left M N).trans hn))
  have hnP : (0:ℝ) < n := (by positivity : 0 < 1/ε).trans hnr
  obtain ⟨c,x,hx,hl⟩ := fractional (by exact_mod_cast hnP) χ
  obtain ⟨P,hP,h⟩ := hN n ((le_max_right _ _).trans hn) χ c x hx
  have hnε := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hnr) hnP
  exact ⟨c,P,hP,by nlinarith only [hl,h,hnε]⟩

/-- The elementary completion estimate already gives the unconditional
one-thirty-sixth asymptotic coefficient for the integral packing. -/
theorem integral_lower_oneThirtySixth :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
      ∃ c : Color, ∃ P : Finset (Triangle (Fin n)),
        IsPacking χ c P ∧ (1/36-ε)*(n:ℝ)^2 ≤ (P.card:ℝ) := by
  apply integral_lower_of_finite_fractional (1/36)
  intro n hn χ
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using Goodman.finite_fractional_lower_completion hn χ

theorem integral_lower_oneFortyEighth :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ χ : Coloring (Fin n),
      ∃ c : Color, ∃ P : Finset (Triangle (Fin n)),
        IsPacking χ c P ∧ (1/48-ε)*(n:ℝ)^2 ≤ (P.card:ℝ) := by
  apply integral_lower_of_finite_fractional (1/48)
  intro n hn χ
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using Goodman.finite_fractional_lower hn χ

end Jacobson.Rounding
