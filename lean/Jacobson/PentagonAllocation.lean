import Mathlib.Tactic

/-! Finite normalization and edge-load algebra for the local packing. -/
namespace Jacobson.Pentagon

open scoped BigOperators

/-- Averaging the biased auxiliary-point distribution preserves its total mass. -/
theorem biased_distribution_total
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (n p t lam : ℝ)
    (hn : n ≠ 0) (hcard : (Fintype.card ι : ℝ) = n)
    (haverage : ∑ i, α i = n*p) :
    ∑ i, (t/n)*(1+lam*(p-α i)) = t := by
  rw [← Finset.mul_sum]
  simp_rw [show ∀ i, 1+lam*(p-α i) = (1+lam*p)-lam*α i by intros; ring]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, haverage]
  field_simp [hn]
  <;> ring

theorem biased_auxiliary_weight_nonnegative
    (α p lam : ℝ) (hα : α ≤ 1) (hp : 0 ≤ p)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    0 ≤ 1+lam*(p-α) := by nlinarith

/-- The equal-size cross-edge load is separately affine in the two
normalized internal degrees, so its four corner values suffice. -/
theorem cross_load_from_corners
    (x y ti tj pi pj lam β : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hβ : 0 ≤ β)
    (h10 : ti*(1+lam*pj) ≤ β)
    (h01 : (1-tj)*(1+lam*pi) ≤ β)
    (h11 : ti*(1-lam+lam*pj)+(1-tj)*(1-lam+lam*pi) ≤ β) :
    ti*x*(1+lam*(pj-y))+(1-tj)*y*(1+lam*(pi-x)) ≤ β := by
  have p00 : 0 ≤ (1-x)*(1-y) := mul_nonneg (by linarith) (by linarith)
  have p10 : 0 ≤ x*(1-y) := mul_nonneg hx (by linarith)
  have p01 : 0 ≤ (1-x)*y := mul_nonneg (by linarith) hy
  have p11 : 0 ≤ x*y := mul_nonneg hx hy
  have b00 := mul_nonneg p00 hβ
  have b10 := mul_le_mul_of_nonneg_left h10 p10
  have b01 := mul_le_mul_of_nonneg_left h01 p01
  have b11 := mul_le_mul_of_nonneg_left h11 p11
  nlinarith

/-- If each of the two size ratios is at most R, the load is multiplied
by at most R. The two directional loads must be nonnegative. -/
theorem unequal_part_load
    (left right rleft rright R β : ℝ)
    (hl : 0 ≤ left) (hr : 0 ≤ right)
    (hrl : rleft ≤ R) (hrr : rright ≤ R)
    (hR : 0 ≤ R) (hbase : left+right ≤ β) :
    rleft*left+rright*right ≤ R*β := by
  have h₁ := mul_le_mul_of_nonneg_right hrl hl
  have h₂ := mul_le_mul_of_nonneg_right hrr hr
  have h₃ := mul_le_mul_of_nonneg_left hbase hR
  nlinarith

/-- Renormalizing a surviving internal-edge distribution with deleted
mass at most loss increases its loads by at most 1/(1-loss). -/
theorem renormalized_load
    (load total β loss : ℝ)
    (hload : load ≤ β) (hβ : 0 ≤ β)
    (htotal : 1-loss ≤ total) (hloss : loss < 1) :
    load / total ≤ β/(1-loss) := by
  have hp : 0 < total := by linarith
  apply (div_le_div_iff₀ hp (by linarith : 0 < 1-loss)).2
  nlinarith

/-- Completing the square in the loss caused by removing bad points. -/
theorem five_part_square_compensation (m r : ℝ) :
    -(m^2)/10-m*r+5*r^2/8 ≥ -(m^2)/2 := by
  nlinarith [sq_nonneg (5*r-4*m)]

theorem bad_point_gain_pays_loss
    (m s η : ℝ) (hm : 0 ≤ m) (hs : 0 < s)
    (hη : m/s ≤ 2*η) :
    m^2/2 ≤ m*s*η := by
  have h := (div_le_iff₀ hs).mp hη
  have hp := mul_le_mul_of_nonneg_left h hm
  nlinarith

/-- Two colour packings with enough combined mass yield the one-colour
target used by the construction. -/
theorem one_color_from_total (redMass blueMass target : ℝ)
    (htotal : 2*target ≤ redMass+blueMass) :
    target ≤ redMass ∨ target ≤ blueMass := by
  by_contra h
  push_neg at h
  linarith

end Jacobson.Pentagon
