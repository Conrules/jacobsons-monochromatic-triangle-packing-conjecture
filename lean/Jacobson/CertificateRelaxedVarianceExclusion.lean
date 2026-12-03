import Jacobson.EffectiveSupportFinalReduction
import Jacobson.StationaryDegree

/-! Use the existing effective-support boxes at the two endpoints actually
needed by the degree and anchor arguments. -/

namespace Jacobson.EffectiveSupport.Sampling

open Filter MeasureTheory Set MomentLimit FiniteModel WeightLimits StationaryDegree
open scoped Topology NNReal

theorem FiniteFloorSupports.exclude_of_relaxed_budget {q V : ℝ} {t : ℝ≥0}
    {ν : Bool → FiniteMeasure Weight} (D : FiniteFloorSupports q t ν)
    (hq₀ : 9/10 ≤ q) (hq₁ : q < 1) (ht₀ : baseCost ≤ (t : ℝ))
    (ht₁ : (t : ℝ) ≤ 1/10) (hV : lawVariance ν ≤ V + 1/5 - 2*baseCost)
    (positive : 0 < excess q V) (high : excess q V / beta q ≤ 0.0021)
    (red : 3*excess q V ≤ 0.002) (support : excess q V / gamma q ≤ 0.025) : False := by
  let (n : ℕ) : Nonempty (Fin (D.order n)) := ⟨⟨0, D.order_pos n⟩⟩
  have hPacked := packedBudget_of_tight_marginals hq₀ hq₁
    D.red_tight D.blue_tight D.red_mass D.blue_mass
  have small := high_density_le_from_budget hq₀ hq₁ ht₀ ht₁ hV hPacked
  have strict : (1/5 : ℝ) + excess q V / beta q < 1/4 := by linarith only [high]
  obtain ⟨T, b, S, hGeometry, hGreedy⟩ :=
    effectiveGeometry_of_capped_samples hq₀ hq₁ D.samples (small.trans_lt strict)
  exact exclusion_of_parameter_budget
    (collectBudgets hq₀ hq₁ ht₀ ht₁ hV hPacked hGreedy hGeometry) positive high red support

theorem CappedSequenceLaws.price_gt_of_relaxed_budget
    {U : Ultrafilter ℕ} {S : ℕ → Example} {price : ℕ → ℝ}
    (D : CappedSequenceLaws U S price) (hU : (↑U : Filter ℕ) ≤ atTop)
    {θ a q V : ℝ} {t : ℝ≥0}
    (hlim : Tendsto (fun n => ((S n).model.bothFees, price n)) atTop
      (𝓝 (((t : ℝ), (t : ℝ)), θ)))
    (ht₀ : baseCost ≤ (t : ℝ)) (ht₁ : (t : ℝ) ≤ 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t : ℝ) ≤ max v.1 v.2)
    (ha : a < 1) (cap : a/(1-a) = q) (hq₀ : 9/10 ≤ q) (hq₁ : q < 1)
    (hV : lawVariance D.ν ≤ V + 1/5 - 2*baseCost)
    (positive : 0 < excess q V) (high : excess q V / beta q ≤ 0.0021)
    (red : 3*excess q V ≤ 0.002) (support : excess q V / gamma q ≤ 0.025) :
    a < θ := by
  by_contra! hθ
  have hθ₁ : θ < 1 := hθ.trans_lt ha
  have hcap : θ/(1-θ) ≤ q := (monotone_blue_cap hθ ha).trans_eq cap
  have ht : 0 < (t : ℝ) := (show 0 < baseCost by norm_num [baseCost]).trans_le ht₀
  have hqhalf : (1/2 : ℝ) ≤ q := by linarith only [hq₀]
  obtain ⟨supports⟩ := D.supports_at hU hlim hqhalf hq₁ hθ₁ hcap ht hmin
  exact supports.exclude_of_relaxed_budget hq₀ hq₁ ht₀ ht₁ hV positive high red support

theorem theta_gt_degree_cutoff_of_relaxed_variance {S : ℕ → Example} {price : ℕ → ℝ}
    {U : Ultrafilter ℕ} (D : CappedSequenceLaws U S price)
    (P : SequencePadding S) (hU : (↑U : Filter ℕ) ≤ atTop) {t : ℝ≥0} {θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees, price n)) atTop
      (𝓝 (((t : ℝ), (t : ℝ)), θ)))
    (ht₀ : baseCost ≤ (t : ℝ)) (ht₁ : (t : ℝ) ≤ 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t : ℝ) ≤ max v.1 v.2)
    (hUniversal : θ ≤ a₀ → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 393/100000 + ε) : a₀ < θ := by
  by_contra! hθ
  have hV := P.variance_bound_for_original D hU hlim.fst_nhds (hUniversal hθ)
  have hVariance : lawVariance D.ν ≤ 393/100000 + 1/5 - 2*baseCost := by
    linarith only [ht₀, hV]
  have contradiction : a₀ < θ := by
    apply D.price_gt_of_relaxed_budget (q := 6197/6303) (V := 393/100000)
      hU hlim ht₀ ht₁ hmin <;>
      first | exact hVariance | norm_num [a₀, excess, baseCost, beta, gamma, min_def]
  exact contradiction.not_ge hθ

/-- The relaxed bounds imply the exact anchor threshold. -/
theorem theta_gt_anchor_of_relaxed_variance {S : ℕ → Example} {price : ℕ → ℝ}
    {U : Ultrafilter ℕ} (D : CappedSequenceLaws U S price)
    (P : SequencePadding S) (hU : (↑U : Filter ℕ) ≤ atTop) {t : ℝ≥0} {θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees, price n)) atTop
      (𝓝 (((t : ℝ), (t : ℝ)), θ)))
    (ht₀ : baseCost ≤ (t : ℝ)) (ht₁ : (t : ℝ) ≤ 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t : ℝ) ≤ max v.1 v.2)
    (hUniversal : θ ≤ a₀ → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 393/100000 + ε)
    (hStationary : a₀ < θ → θ ≤ 12500/25091 → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 178/100000 + ε) :
    12500/25091 < θ := by
  have first := theta_gt_degree_cutoff_of_relaxed_variance D P hU hlim ht₀ ht₁ hmin hUniversal
  by_contra! hθ
  have hV₂ := P.variance_bound_for_original D hU hlim.fst_nhds (hStationary first hθ)
  have secondVariance : lawVariance D.ν ≤ 178/100000 + 1/5 - 2*baseCost := by
    linarith only [ht₀, hV₂]
  have contradiction : 12500/25091 < θ := by
    apply D.price_gt_of_relaxed_budget (q := 12500/12591) (V := 178/100000)
      hU hlim ht₀ ht₁ hmin <;>
      first | exact secondVariance | norm_num [excess, baseCost, beta, gamma, min_def]
  exact contradiction.not_ge hθ

/-- A slightly tighter variance target allows the checked near-half
anchor theorem to be used with its existing finite error allowance. -/
theorem theta_gt_4982_of_relaxed_variance {S : ℕ → Example} {price : ℕ → ℝ}
    {U : Ultrafilter ℕ} (D : CappedSequenceLaws U S price)
    (P : SequencePadding S) (hU : (↑U : Filter ℕ) ≤ atTop) {t : ℝ≥0} {θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees, price n)) atTop
      (𝓝 (((t : ℝ), (t : ℝ)), θ)))
    (ht₀ : baseCost ≤ (t : ℝ)) (ht₁ : (t : ℝ) ≤ 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t : ℝ) ≤ max v.1 v.2)
    (hUniversal : θ ≤ a₀ → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 393/100000 + ε)
    (hStationary : a₀ < θ → θ ≤ 2491/5000 → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 176/100000 + ε) :
    2491/5000 < θ := by
  have first := theta_gt_degree_cutoff_of_relaxed_variance D P hU hlim ht₀ ht₁ hmin hUniversal
  by_contra! hθ
  have hV := P.variance_bound_for_original D hU hlim.fst_nhds (hStationary first hθ)
  have hVariance : lawVariance D.ν ≤ 176/100000 + 1/5 - 2*baseCost := by
    linarith only [ht₀, hV]
  have contradiction : 2491/5000 < θ := by
    apply D.price_gt_of_relaxed_budget (q := 2491/2509) (V := 176/100000)
      hU hlim ht₀ ht₁ hmin <;>
      first | exact hVariance | norm_num [excess, baseCost, beta, gamma, min_def]
  exact contradiction.not_ge hθ

#print axioms theta_gt_anchor_of_relaxed_variance
#print axioms theta_gt_4982_of_relaxed_variance

end Jacobson.EffectiveSupport.Sampling
