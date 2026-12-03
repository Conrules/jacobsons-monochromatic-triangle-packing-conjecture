import Jacobson.EffectiveSupportFiniteLightRoot
import Jacobson.EffectiveSupportFiniteNearTemplate
import Jacobson.PentagonFiniteRootComparison

namespace Jacobson.CappedLimit

open Filter Set FiniteModel MomentLimit StationaryReduction
open EffectiveSupport EffectiveSupport.Sampling
open scoped Topology NNReal

/-- A light five-cycle on the tail of the finite sequence and a limiting
price above the second cutoff force an actual near-pentagon partition. -/
theorem exists_partition_of_large_price_and_light_roots {S : ℕ → Example}
    {price : ℕ → ℝ} {t θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)))
    (hprice : ∀ n, price n ≤ 1/2) (hstat : ∀ n, RowStationary (S n).model (price n))
    (hθ : 2491/5000 < θ) (ht₀ : baseCost ≤ t) (ht₁ : t < 1/10)
    (hLight : ∃ᶠ n in atTop, ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000) :
    ∃ n, ∃ label : (S n).V → Fin 5,
      (∀ i, |(S n).model.partMass label i-1/5| < 4/1000) ∧
      (S n).model.wrongCrossMass label < 57/1000000 ∧
      (S n).model.fee .red < 1/10 ∧ (S n).model.fee .blue < 1/10 := by
  obtain ⟨n,r,hm,hW,hD,hRoot,hFloor,hR,hB⟩ :=
    exists_finite_anchor_inputs hlim hprice hstat hθ ht₀ ht₁ hLight
  have hfee : (S n).model.fee .red+(S n).model.fee .blue ≤ 1/5 := by
    linarith only [hR,hB]
  obtain ⟨hSize,hWrong⟩ := FiniteModel.PentagonRoots.actual_root_quantitative_local_bounds hm hD hRoot hfee hFloor hW
  obtain ⟨label,ha,hb⟩ := FiniteModel.PentagonRoots.exists_near_pentagon_partition hm hD hfee hW hSize hWrong
  exact ⟨n,label,ha,hb,hR,hB⟩

/-- The finite weak-law exclusion and the degree-corrected root argument
use the same original capped models and the same padded observations. -/
theorem near_partition_of_padded_observations {S : ℕ → Example} {price : ℕ → ℝ}
    (P : SequencePadding S) {U : Ultrafilter ℕ} (hU : (↑U : Filter ℕ) ≤ atTop)
    {t : ℝ≥0} {θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 (((t:ℝ),(t:ℝ)),θ)))
    (hprice : ∀ n, price n ≤ 1/2) (hstat : ∀ n, RowStationary (S n).model (price n))
    (hcap : ∀ n, CappedReduction.EdgeCapped (S n).model (price n))
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) < 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (hUniversal : ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 3297/1000000+ε)
    (hConditional : 12394/25000 < θ → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 219/125000+ε)
    {mean100 meanFactor : ℝ}
    (h100 : Tendsto (fun n => (P.paddedExample n).meanPentagonScore (1/10)) ↑U (𝓝 mean100))
    (hFactor : Tendsto (fun n => (P.paddedExample n).meanPentagonFactor) ↑U (𝓝 meanFactor))
    (hScore : (2184949338239110349:ℝ)/120000000000000000000 ≤ mean100)
    (hUpper : meanFactor ≤ 1/26) :
    ∃ n, ∃ label : (S n).V → Fin 5,
      (∀ i, |(S n).model.partMass label i-1/5| < 4/1000) ∧
      (S n).model.wrongCrossMass label < 57/1000000 ∧
      (S n).model.fee .red < 1/10 ∧ (S n).model.fee .blue < 1/10 := by
  have hp (n : ℕ) : price n < 1 := (hprice n).trans_lt (by norm_num)
  obtain ⟨D⟩ := exists_cappedSequenceLaws U hU S price hp hcap
  have hθ := theta_gt4982_of_sequence_padding D P hU hlim ht₀ ht₁.le hmin hUniversal hConditional
  have hLight := P.frequently_light_roots U hU h100 hFactor hScore hUpper
  exact exists_partition_of_large_price_and_light_roots hlim hprice hstat hθ ht₀ ht₁ hLight

#print axioms exists_partition_of_large_price_and_light_roots
#print axioms near_partition_of_padded_observations

end Jacobson.CappedLimit
