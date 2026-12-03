import Jacobson.RoundingCapDual
import Jacobson.RoundingQuantized
import Jacobson.RoundingCopies


/-! Uniform conversion of real fractional triangle packings to integral
ones. The triangle removal lemma repairs a soft dual so that small
individual fractional weights suffice. The workspace's proved low-codegree
multihypergraph coloring theorem then rounds those weights. -/
namespace Jacobson.Rounding

open Finset

/-- Every fractional packing admits an arbitrarily close packing with
any fixed positive upper bound on each triangle's weight, for all large
enough vertex sets. -/
theorem uniform_capped_approximation (δ ε : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (χ : Coloring (Fin n)) (c : Color)
      (x : Triangle (Fin n) → ℝ), IsFractionalPacking χ c x →
      ∃ p : Triangle (Fin n) → ℝ, IsFractionalPacking χ c p ∧
        (∀ t, p t ≤ δ) ∧ packingMass x - ε*(n:ℝ)^2 ≤ packingMass p := by
  obtain ⟨N,hN⟩ := repair_soft_cover δ ε hδ hε
  refine ⟨N,?_⟩
  intro n hn χ c x hx
  obtain ⟨p,y,z,hp,hcap,hy,_,hz,hsoft,hd⟩ := cappedPacking_dual χ c hδ hδ₁
  have hzero : 0 ≤ coverMass y := sum_nonneg fun e _ => (hy e).1
  have hmass : packingMass p ≤ (n:ℝ)^2 := by simpa using packing_mass_le_square hp
  obtain ⟨w,hw,hcost⟩ := hN n hn χ c y z hy hz hsoft (by linarith only [hzero,hmass,hd])
  have hs := packingMass_le_coverMass hx hw
  have hnon : 0 ≤ δ*(∑ t,z t) := mul_nonneg hδ.le (sum_nonneg fun t _ => hz t)
  exact ⟨p,hp,hcap,by linarith only [hs,hcost,hnon,hd]⟩

/-- The exact uniform triangle rounding contract in Statement.lean.
Its threshold depends on the desired error alone. -/
theorem uniformTriangleRounding_of_kahn (K : AlonKim.Reduction.Kahn 3) : UniformTriangleRounding := by
  intro ε hε
  obtain ⟨α,hα₀,hα₁⟩ := exists_rat_btwn (show (0:ℝ) < ε/2 by positivity)
  have hα : (0:ℚ) < α := by exact_mod_cast hα₀
  obtain ⟨ξ,hξ,hr⟩ := small_weight_rounding K α hα
  let δ := min ξ 1
  have hδ : 0 < δ := lt_min hξ zero_lt_one
  obtain ⟨N,hN⟩ := uniform_capped_approximation δ (ε/2) hδ (min_le_right _ _) (by positivity)
  refine ⟨N,?_⟩
  intro n hn χ c x hx
  obtain ⟨p,hp,hcap,hm⟩ := hN n hn χ c x hx
  obtain ⟨P,hP,hP'⟩ := hr χ c p hp (fun t => (hcap t).trans (min_le_left _ _))
  have hcard : (P.card:ℝ) ≤ (n:ℝ)^2 := by
    simpa only [integralWeights_mass,Fintype.card_fin] using packing_mass_le_square hP.fractional
  have hc := mul_le_mul_of_nonneg hα₁.le hcard hα₀.le (sq_nonneg (n:ℝ))
  exact ⟨P,hP,by nlinarith only [hm,hP',hc]⟩


end Jacobson.Rounding
