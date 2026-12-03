import Jacobson.FiniteStationarity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A finite probability space realizes arbitrarily prescribed Bernoulli
marginals without rounding the probabilities. -/
namespace Jacobson.BitLaw

open Finset
variable {I : Type} [Fintype I]

private noncomputable def coin (a : ℝ) (b : Bool) : ℝ := if b then a else 1-a

noncomputable def mass (p : I → ℝ) (v : I → Bool) : ℝ := ∏ i, coin (p i) (v i)

theorem nonneg {p : I → ℝ} (hp : p ∈ Set.Icc 0 1) (v : I → Bool) :
    0 ≤ mass p v := by
  apply prod_nonneg
  intro i _
  cases h : v i <;> simp only [coin,h,Bool.false_eq_true,if_false,if_true]
  · exact sub_nonneg.mpr (hp.2 i)
  · exact hp.1 i

theorem total [DecidableEq I] (p : I → ℝ) : ∑ v, mass p v = 1 := by
  classical
  unfold mass
  rw [← Fintype.prod_sum]
  simp [Fintype.sum_bool,coin]

theorem marginal [DecidableEq I] (p : I → ℝ) (e : I) (f : Bool → ℝ) :
    (∑ v, mass p v * f (v e)) = (1-p e)*f false + p e*f true := by
  classical
  let g (i : I) (b : Bool) := coin (p i) b * (if i=e then f b else 1)
  have hv (v : I → Bool) : (∏ i, g i (v i)) = mass p v * f (v e) := by
    simp only [g,Finset.prod_mul_distrib,mass]
    simp
  simp_rw [← hv]
  rw [← Fintype.prod_sum]
  have h (i : I) : (∑ b, g i b) =
      if i=e then (1-p e)*f false + p e*f true else 1 := by
    by_cases hi : i=e
    · subst i
      simp [g,coin,Fintype.sum_bool,add_comm]
    · simp [g,hi,coin,Fintype.sum_bool]
  simp_rw [h]
  simp

end Jacobson.BitLaw
