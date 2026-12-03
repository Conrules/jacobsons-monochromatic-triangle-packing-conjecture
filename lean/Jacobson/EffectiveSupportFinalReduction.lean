import Jacobson.EffectiveSupportFiniteOrientation
import Jacobson.EffectiveSupportFiniteAnchorClosure
import Jacobson.FiniteBlowupTemplate

namespace Jacobson.CappedLimit

open Filter Set MomentLimit FiniteModel StationaryReduction
open EffectiveSupport EffectiveSupport.Sampling
open scoped Topology NNReal

/-- The external observations in the analytical reduction, all on the same padded
sequence and ultrafilter. The variance in the second observation uses the price
range proved from the first observation. -/
structure PaddedExclusionObservations {S : ℕ → Example}
    (P : SequencePadding S) (U : Ultrafilter ℕ) (θ : ℝ)
    (pentagonCeiling : ℝ := 1/26) : Prop where
  universalVariance : ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
    (P.model n).weightVariance ≤ 3297/1000000+ε
  stationaryVariance : 6197/12500 < θ → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
    (P.model n).weightVariance ≤ 219/125000+ε
  lightScore : ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
    (2184949338239110349:ℝ)/120000000000000000000-ε ≤
      (P.paddedExample n).meanPentagonScore (1/10)
  pentagonFactor : ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
    (P.paddedExample n).meanPentagonFactor ≤ pentagonCeiling+ε

/-- The light score and pentagon-factor bounds give a light root without
any separate convergence hypothesis on those two observables. -/
theorem PaddedExclusionObservations.frequently_light_of_ceiling {S : ℕ → Example}
    {P : SequencePadding S} {U : Ultrafilter ℕ} {θ ceiling : ℝ}
    (hCeiling : ceiling ≤ 387/10000)
    (H : PaddedExclusionObservations P U θ ceiling) (hU : (↑U : Filter ℕ) ≤ atTop) :
    ∃ᶠ n in atTop, ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000 := by
  have he : ∀ᶠ n in (↑U : Filter ℕ), ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000 := by
    filter_upwards [H.lightScore (1/100000) (by norm_num),H.pentagonFactor (1/100000) (by norm_num)]
      with n hscore hfactor
    have hpositive : 0 < (P.paddedExample n).meanPentagonScore (53/1000) := by
      rw [meanPentagonScore_53_identity]
      linarith only [hscore,hfactor,hCeiling]
    obtain ⟨r,hr⟩ := light_root_of_positive_score (P.paddedExample n) (by norm_num) hpositive
    have hr' : r.weightSum < 53/1000 := hr
    exact ⟨r.unpad (hs := P.unit_interval n),(r.unpad_weightSum_le (hs := P.unit_interval n)).trans_lt hr'⟩
  exact he.frequently.filter_mono hU

theorem PaddedExclusionObservations.frequently_light {S : ℕ → Example}
    {P : SequencePadding S} {U : Ultrafilter ℕ} {θ : ℝ}
    (H : PaddedExclusionObservations P U θ) (hU : (↑U : Filter ℕ) ≤ atTop) :
    ∃ᶠ n in atTop, ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000 :=
  H.frequently_light_of_ceiling (by norm_num) hU

/-- Finite-model formulation of the terminal local packing input. -/
def WeightedNearTemplateExclusion (u δ : ℝ) : Prop :=
  ∀ E : Example, ∀ label : E.V → Fin 5,
    (∀ i, |E.model.partMass label i-1/5| < u) →
    E.model.wrongCrossMass label < δ →
    1/10 ≤ max (E.model.fee .red) (E.model.fee .blue)

theorem weighted_near_template_exclusion_of_finite_packing {u δ : ℝ}
    (pack : Blowup.NearTemplatePacking u δ) : WeightedNearTemplateExclusion u δ := by
  classical
  exact fun E label hmass hwrong => Blowup.fee_ge_of_weighted_template E.model label pack hmass hwrong

/-- The weighted near-template conclusion applies to the original models
after both price exclusions and the light-root argument. -/
theorem no_capped_counterexample_of_padded_observations_with_ceiling
    {S : ℕ → Example} {price : ℕ → ℝ} {P : SequencePadding S} {U : Ultrafilter ℕ}
    (hU : (↑U : Filter ℕ) ≤ atTop) {t : ℝ≥0} {θ ceiling : ℝ}
    (hCeiling : ceiling ≤ 387/10000)
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 (((t:ℝ),(t:ℝ)),θ)))
    (hprice : ∀ n, price n ≤ 1/2) (hstat : ∀ n, RowStationary (S n).model (price n))
    (hcap : ∀ n, CappedReduction.EdgeCapped (S n).model (price n))
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) < 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (H : PaddedExclusionObservations P U θ ceiling)
    (pack : WeightedNearTemplateExclusion (4/1000) (57/1000000)) : False := by
  have hlt (n : ℕ) : price n < 1 := (hprice n).trans_lt (by norm_num)
  obtain ⟨D⟩ := exists_cappedSequenceLaws U hU S price hlt hcap
  have hθ := theta_gt4982_of_sequence_padding D P hU hlim ht₀ ht₁.le hmin H.universalVariance
    (fun h => H.stationaryVariance (by linarith only [h]))
  obtain ⟨n,label,hmass,hwrong,hR,hB⟩ :=
    exists_partition_of_large_price_and_light_roots hlim hprice hstat hθ ht₀ ht₁ (H.frequently_light_of_ceiling hCeiling hU)
  exact ((max_lt hR hB).not_ge (pack (S n) label hmass hwrong))

theorem no_capped_counterexample_of_padded_observations
    {S : ℕ → Example} {price : ℕ → ℝ} {P : SequencePadding S} {U : Ultrafilter ℕ}
    (hU : (↑U : Filter ℕ) ≤ atTop) {t : ℝ≥0} {θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 (((t:ℝ),(t:ℝ)),θ)))
    (hprice : ∀ n, price n ≤ 1/2) (hstat : ∀ n, RowStationary (S n).model (price n))
    (hcap : ∀ n, CappedReduction.EdgeCapped (S n).model (price n))
    (ht₀ : baseCost ≤ (t:ℝ)) (ht₁ : (t:ℝ) < 1/10)
    (hmin : ∀ v ∈ FiniteModel.attainable, (t:ℝ) ≤ max v.1 v.2)
    (H : PaddedExclusionObservations P U θ)
    (pack : WeightedNearTemplateExclusion (4/1000) (57/1000000)) : False :=
  no_capped_counterexample_of_padded_observations_with_ceiling hU (by norm_num)
    hlim hprice hstat hcap ht₀ ht₁ hmin H pack

theorem baseCost_le_of_no_exact_base_model {S : ℕ → Example} {t : ℝ}
    (hlim : Tendsto (fun n => (S n).model.bothFees) atTop (𝓝 (t,t)))
    (hbase : ∀ E : Example, (∀ c, E.model.fee c = baseCost) → False) : baseCost ≤ t := by
  by_contra! ht
  have hev : ∀ᶠ n in atTop, (S n).model.fee .red < baseCost ∧ (S n).model.fee .blue < baseCost :=
    (hlim.fst_nhds.eventually_lt_const ht).and (hlim.snd_nhds.eventually_lt_const ht)
  obtain ⟨n,hR,hB⟩ := hev.exists
  have hf (c : Color) : (S n).model.fee c ≤ baseCost := by
    cases c
    · exact hR.le
    · exact hB.le
  obtain ⟨p,hp,hFee⟩ := (S n).model.exists_joint_padding hf (by norm_num [baseCost])
  exact hbase ⟨(S n).V,(S n).finite,(S n).model.pad p hp⟩ hFee

/-- End-to-end reduction to the exact base certificate, the observations
on one padded minimizing sequence, and the local packing assertion. -/
theorem fractional_jacobson_of_padded_exclusion_with_ceiling {ceiling : ℝ}
    (hCeiling : ceiling ≤ 387/10000)
    (hbase : ∀ E : Example, (∀ c, E.model.fee c = baseCost) → False)
    (hObs : ∀ (S : ℕ → Example) (price : ℕ → ℝ) (t θ : ℝ) (P : SequencePadding S)
      (U : Ultrafilter ℕ), (↑U : Filter ℕ) ≤ atTop →
      Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)) →
      (∀ n, price n ∈ Ioc (0:ℝ) (1/2) ∧ RowStationary (S n).model (price n) ∧
        CappedReduction.EdgeCapped (S n).model (price n)) →
      baseCost ≤ t → t < 1/10 →
      (∀ v ∈ closure attainable, t ≤ max v.1 v.2) →
      PaddedExclusionObservations P U θ ceiling)
    (pack : WeightedNearTemplateExclusion (4/1000) (57/1000000)) :
    FractionalJacobsonLowerBound := by
  obtain ⟨t,θ,htpos,htle,_,hfloor,hequiv,S,price,hstation,hlim⟩ :=
    balanced_stationary_capped_sequence_oriented
  apply hequiv.mpr
  by_contra htne
  have htlt := lt_of_le_of_ne htle htne
  have htbase := baseCost_le_of_no_exact_base_model hlim.fst_nhds hbase
  obtain ⟨P⟩ := SequencePadding.exists_of_fee_limit htlt hlim.fst_nhds
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have H := hObs S price t θ P U hU hlim hstation htbase htlt hfloor
  let t' : ℝ≥0 := ⟨t,(by norm_num : (0:ℝ) ≤ 1/24).trans htpos⟩
  exact no_capped_counterexample_of_padded_observations_with_ceiling (t := t') hU hCeiling hlim
    (fun n => (hstation n).1.2) (fun n => (hstation n).2.1) (fun n => (hstation n).2.2)
    htbase htlt (fun v hv => hfloor v (subset_closure hv)) H pack

theorem fractional_jacobson_of_padded_exclusion
    (hbase : ∀ E : Example, (∀ c, E.model.fee c = baseCost) → False)
    (hObs : ∀ (S : ℕ → Example) (price : ℕ → ℝ) (t θ : ℝ) (P : SequencePadding S)
      (U : Ultrafilter ℕ), (↑U : Filter ℕ) ≤ atTop →
      Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)) →
      (∀ n, price n ∈ Ioc (0:ℝ) (1/2) ∧ RowStationary (S n).model (price n) ∧
        CappedReduction.EdgeCapped (S n).model (price n)) →
      baseCost ≤ t → t < 1/10 →
      (∀ v ∈ closure attainable, t ≤ max v.1 v.2) →
      PaddedExclusionObservations P U θ)
    (pack : WeightedNearTemplateExclusion (4/1000) (57/1000000)) :
    FractionalJacobsonLowerBound :=
  fractional_jacobson_of_padded_exclusion_with_ceiling (by norm_num) hbase hObs pack

#print axioms PaddedExclusionObservations.frequently_light
#print axioms no_capped_counterexample_of_padded_observations
#print axioms fractional_jacobson_of_padded_exclusion

end Jacobson.CappedLimit
