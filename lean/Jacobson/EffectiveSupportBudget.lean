import Jacobson.EffectiveSupportIntervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace Jacobson.EffectiveSupport

/-- Slice of the packing marginal data used by the effective-support argument.
The triangle estimates give the last four inequalities upon integration. -/
structure PackedBudget (q t VR VB HR HB s : ℝ) : Prop where
  red_variance_nonnegative : 0 ≤ VR
  blue_high_has_mass : t ≤ HB
  blue_support_has_mass : 2*t ≤ s
  red_count : (HR-t)/3 ≤ VR
  blue_count : gamma q*(s-2*t) + beta q*(HB-t) ≤ VB-2*q*(1-q)*t

/-- Greedy class estimates in terms of the total density of high edges. -/
structure GreedyBounds (T b HR HB : ℝ) : Prop where
  T_bound : T ≤ HR+HB-1/5
  missing_neighbors : b*(1/5 - √(4/5*T)) ≤ HR+HB-1/5-T

theorem gamma_positive {q : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1) :
    0 < gamma q := by
  unfold gamma
  exact mul_pos (by linarith only [hq₁]) (by linarith only [hq₀])

theorem beta_bounds {q : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1) :
    0 < beta q ∧ beta q < 1/3 := by
  have h₀ := mul_nonneg (show 0 ≤ 1-q by linarith only [hq₁]) (show 0 ≤ 4*q-2 by linarith only [hq₀])
  have h₁ := mul_le_mul (show 1-q ≤ 1/10 by linarith only [hq₀])
    (show 4*q-2 ≤ 2 by linarith only [hq₁]) (show 0 ≤ 4*q-2 by linarith only [hq₀])
    (show (0:ℝ) ≤ 1/10 by norm_num)
  have h₂ := mul_le_mul (show 1-q ≤ 1/10 by linarith only [hq₀])
    (show 8*q-4 ≤ 4 by linarith only [hq₁]) (show 0 ≤ 8*q-4 by linarith only [hq₀])
    (show (0:ℝ) ≤ 1/10 by norm_num)
  have h₃ := mul_pos (show 0 < 1-q by linarith only [hq₁]) (show 0 < 4*q-2 by linarith only [hq₀])
  unfold beta gamma
  refine ⟨lt_min (by nlinarith only [h₁]) (by nlinarith only [h₂]), ?_⟩
  exact (min_le_left _ _).trans_lt (by nlinarith only [h₃])

/-- Turn the integrated triangle counts and the low-edge greedy bounds into the
joint budget used for the two explicit exclusions. -/
theorem collectBudgets {q U t VR VB HR HB s T b S : ℝ}
    (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : VR+VB ≤ U+1/5-2*baseCost)
    (hPacked : PackedBudget q t VR VB HR HB s)
    (hGreedy : GreedyBounds T b HR HB)
    (hGeometry : Geometry T b HR S s) :
    FinalBudgets q U (gamma q*(s-2*t)) T b HR S s := by
  let Y := gamma q*(s-2*t)
  let X := excess q U
  have hγ := gamma_positive hq₀ hq₁
  obtain ⟨hβ, hβ₁⟩ := beta_bounds hq₀ hq₁
  have hY₀ : 0 ≤ Y := mul_nonneg hγ.le (sub_nonneg.mpr hPacked.blue_support_has_mass)
  have hY₁ : Y ≤ VB-2*q*(1-q)*t := by
    have hx := mul_nonneg hβ.le (sub_nonneg.mpr hPacked.blue_high_has_mass)
    dsimp [Y]
    linarith only [hPacked.blue_count, hx]
  have hVx : VR+(VB-2*q*(1-q)*t) ≤ X := by
    have hqprod : 0 ≤ 2*q*(1-q) :=
      mul_nonneg (by linarith only [hq₀]) (by linarith only [hq₁])
    have hcost := mul_le_mul_of_nonneg_left ht₀ hqprod
    dsimp [X, excess]
    linarith only [hV, hcost]
  have hY₂ : Y ≤ X := by linarith only [hY₁, hVx, hPacked.red_variance_nonnegative]
  have hHRed : HR ≤ 1/10+3*(X-Y) := by
    linarith only [hPacked.red_count, ht₁, hY₁, hVx]
  have hpayR : beta q*(HR-t) ≤ VR := by
    have hmul := mul_le_mul_of_nonneg_right hβ₁.le hPacked.red_variance_nonnegative
    have hR : HR-t ≤ 3*VR := by linarith only [hPacked.red_count]
    have hmul₂ := mul_le_mul_of_nonneg_left hR hβ.le
    linarith only [hmul, hmul₂]
  have hhigh : HR+HB-1/5 ≤ (X-Y)/beta q := by
    apply (le_div_iff₀ hβ).mpr
    have h₀ := mul_le_mul_of_nonneg_left (show 2*t ≤ 1/5 by linarith only [ht₁]) hβ.le
    dsimp [Y]
    nlinarith only [hpayR, hPacked.blue_count, hVx, h₀]
  have hs : s ≤ 1/5+Y/gamma q := by
    have hY : Y/gamma q = s-2*t := by
      dsimp [Y]
      field_simp
    rw [hY]
    linarith only [ht₁]
  refine ⟨hGeometry, hY₀, hY₂, hGreedy.T_bound.trans hhigh, ?_, hHRed, hs⟩
  exact hGreedy.missing_neighbors.trans (sub_le_sub_right hhigh _)

theorem excludePackedAt4966 {t VR VB HR HB s T b S : ℝ}
    (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : VR+VB ≤ (3297/1000000)+1/5-2*baseCost)
    (hPacked : PackedBudget (2483/2517) t VR VB HR HB s)
    (hGreedy : GreedyBounds T b HR HB)
    (hGeometry : Geometry T b HR S s) : False := by
  exact excludeAt4966 (collectBudgets (by norm_num) (by norm_num) ht₀ ht₁ hV hPacked hGreedy hGeometry)

theorem excludePackedAt4982 {t VR VB HR HB s T b S : ℝ}
    (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : VR+VB ≤ (219/125000)+1/5-2*baseCost)
    (hPacked : PackedBudget (2491/2509) t VR VB HR HB s)
    (hGreedy : GreedyBounds T b HR HB)
    (hGeometry : Geometry T b HR S s) : False := by
  exact excludeAt4982 (collectBudgets (by norm_num) (by norm_num) ht₀ ht₁ hV hPacked hGreedy hGeometry)

#print axioms collectBudgets
#print axioms excludePackedAt4966
#print axioms excludePackedAt4982

end Jacobson.EffectiveSupport
