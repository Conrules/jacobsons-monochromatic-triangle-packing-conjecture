import Jacobson.EffectiveSupportLimit
import Jacobson.EffectiveSupportMarginals
import Mathlib.Topology.Algebra.Order.Field

namespace Jacobson.EffectiveSupport

open Filter
open scoped Topology

/-- Finite covers approaching the required three pair statistics.
The capped pair tests are allowed to be discontinuous in the weights. -/
structure CappedSamples (q HR HB s : ℝ) (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] where
  cover : ∀ n, FiniteCover (V n)
  cap : ∀ n (u v : V n), u ≠ v → (cover n).color u v = true → (cover n).weight u v ≤ q
  order_grows : Tendsto (fun n => Fintype.card (V n)) atTop atTop
  red_converges : Tendsto (fun n => (cover n).highRedDensity) atTop (𝓝 HR)
  blue_converges : Tendsto (fun n => (cover n).highBlueDensity) atTop (𝓝 HB)
  support_converges : Tendsto (fun n => (cover n).supportDensity q) atTop (𝓝 s)

private theorem diagonal_converges {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (hg : Tendsto (fun n => Fintype.card (V n)) atTop atTop) :
    Tendsto (fun n => loopDensity (V n)) atTop (𝓝 0) := by
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hLoop : Tendsto (fun n => (Fintype.card (V n) : ℝ)⁻¹) atTop (𝓝 0) := hInv.comp (hCast.comp hg)
  simpa only [loopDensity, one_div] using hLoop

theorem high_density_le_from_budget {q U t VR VB HR HB s : ℝ}
    (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : VR+VB ≤ U+1/5-2*baseCost)
    (hP : PackedBudget q t VR VB HR HB s) :
    HR+HB ≤ 1/5 + excess q U / beta q := by
  obtain ⟨hβ, hβ₁⟩ := beta_bounds hq₀ hq₁
  have hγ := gamma_positive hq₀ hq₁
  have hYS := mul_nonneg hγ.le (sub_nonneg.mpr hP.blue_support_has_mass)
  have hR₀ : HR-t ≤ 3*VR := by linarith only [hP.red_count]
  have hR₁ := mul_le_mul_of_nonneg_left hR₀ hβ.le
  have hR₂ := mul_le_mul_of_nonneg_right hβ₁.le hP.red_variance_nonnegative
  have hqprod : 0 ≤ 2*q*(1-q) := mul_nonneg (by linarith) (sub_nonneg.mpr hq₁.le)
  have hcost := mul_le_mul_of_nonneg_left ht₀ hqprod
  have ht := mul_le_mul_of_nonneg_left (show 2*t ≤ 1/5 by linarith only [ht₁]) hβ.le
  have hpay : (HR+HB-1/5)*beta q ≤ excess q U := by
    unfold excess
    nlinarith only [hYS, hR₁, hR₂, hcost, ht, hV, hP.blue_count]
  have h := (le_div_iff₀ hβ).mpr hpay
  linarith only [h]

theorem effectiveGeometry_of_capped_samples {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {q HR HB s : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (samples : CappedSamples q HR HB s V) (hsmall : HR+HB < 1/4) :
    ∃ T b S, Geometry T b HR S s ∧ GreedyBounds T b HR HB :=
  effectiveGeometry_of_finite_samples samples.cover hq₀ hq₁ samples.cap
    (diagonal_converges samples.order_grows)
    samples.red_converges samples.blue_converges samples.support_converges hsmall

private theorem exclude_from_samples {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {q U t VR VB HR HB s : ℝ} (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : VR+VB ≤ U+1/5-2*baseCost)
    (hpacked : PackedBudget q t VR VB HR HB s) (samples : CappedSamples q HR HB s V)
    (hparam : 1/5 + excess q U / beta q < 1/4)
    (hexclude : ∀ {Y T b S}, FinalBudgets q U Y T b HR S s → False) : False := by
  have hHR := high_density_le_from_budget hq₀ hq₁ ht₀ ht₁ hV hpacked
  obtain ⟨T,b,S,hG,hGreedy⟩ := effectiveGeometry_of_capped_samples hq₀ hq₁ samples (hHR.trans_lt hparam)
  exact hexclude (collectBudgets hq₀ hq₁ ht₀ ht₁ hV hpacked hGreedy hG)

theorem excludeSamplesAt4966 {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {t VR VB HR HB s : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : VR+VB ≤ (3297/1000000)+1/5-2*baseCost)
    (hP : PackedBudget (2483/2517) t VR VB HR HB s)
    (samples : CappedSamples (2483/2517) HR HB s V) : False :=
  exclude_from_samples (by norm_num) (by norm_num) ht₀ ht₁ hV hP samples
    (by norm_num [excess, baseCost, beta, gamma, min_def]) excludeAt4966

theorem excludeSamplesAt4982 {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {t VR VB HR HB s : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : VR+VB ≤ (219/125000)+1/5-2*baseCost)
    (hP : PackedBudget (2491/2509) t VR VB HR HB s)
    (samples : CappedSamples (2491/2509) HR HB s V) : False :=
  exclude_from_samples (by norm_num) (by norm_num) ht₀ ht₁ hV hP samples
    (by norm_num [excess, baseCost, beta, gamma, min_def]) excludeAt4982

open MeasureTheory Set
open Jacobson.TightMeasure

theorem excludeMarginalAt4966 {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {μR μB : Measure ℝ} {τR τB : Measure Triple}
    [IsFiniteMeasure μR] [IsFiniteMeasure μB] [IsFiniteMeasure τR] [IsFiniteMeasure τB]
    {t : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : (∫ x, variance x ∂μR)+(∫ x, variance x ∂μB) ≤ (3297/1000000)+1/5-2*baseCost)
    (R : TightMarginalData μR τR 1) (B : TightMarginalData μB τB (2483/2517))
    (hR : τR.real univ = t) (hB : τB.real univ = t)
    (samples : CappedSamples (2483/2517) (∫ x, high x ∂μR)
      (∫ x, high x ∂μB) (∫ x, clipped (1-2483/2517) x ∂μB) V) : False :=
  excludeSamplesAt4966 ht₀ ht₁ hV
    (packedBudget_of_tight_marginals (by norm_num) (by norm_num) R B hR hB) samples

theorem excludeMarginalAt4982 {V : ℕ → Type*}
    [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    {μR μB : Measure ℝ} {τR τB : Measure Triple}
    [IsFiniteMeasure μR] [IsFiniteMeasure μB] [IsFiniteMeasure τR] [IsFiniteMeasure τB]
    {t : ℝ} (ht₀ : baseCost ≤ t) (ht₁ : t ≤ 1/10)
    (hV : (∫ x, variance x ∂μR)+(∫ x, variance x ∂μB) ≤ (219/125000)+1/5-2*baseCost)
    (R : TightMarginalData μR τR 1) (B : TightMarginalData μB τB (2491/2509))
    (hR : τR.real univ = t) (hB : τB.real univ = t)
    (samples : CappedSamples (2491/2509) (∫ x, high x ∂μR)
      (∫ x, high x ∂μB) (∫ x, clipped (1-2491/2509) x ∂μB) V) : False :=
  excludeSamplesAt4982 ht₀ ht₁ hV
    (packedBudget_of_tight_marginals (by norm_num) (by norm_num) R B hR hB) samples

theorem monotone_blue_cap {θ h : ℝ} (hθ : θ ≤ h) (hh : h < 1) :
    θ/(1-θ) ≤ h/(1-h) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1-θ) (sub_pos.mpr hh)).mpr
  nlinarith only [hθ]

#print axioms excludeMarginalAt4966
#print axioms excludeMarginalAt4982

end Jacobson.EffectiveSupport
