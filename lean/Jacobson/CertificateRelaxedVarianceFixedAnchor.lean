import Jacobson.CertificateRelaxedVarianceExclusion
import Jacobson.ManuscriptReduction

/-! The lower-density-free route can retain the previously checked
finite anchor and its original constants. -/
namespace Jacobson.CappedLimit

open Filter Set MomentLimit FiniteModel EffectiveSupport EffectiveSupport.Sampling
open scoped Topology

theorem frequently_light_of_numerical_bounds {S : ℕ → Example}
    (P : SequencePadding S) (U : Ultrafilter ℕ) (hU : (↑U : Filter ℕ) ≤ atTop)
    {ceiling : ℝ} (hCeiling : ceiling ≤ 387/10000)
    (hLight : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (2184949338239110349 : ℝ)/120000000000000000000 ≤ E.meanPentagonScore (1/10))
    (hInduced : Pentagon.FiniteInducibilityBound ceiling) :
    ∃ᶠ n in atTop, ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000 := by
  have hFee := P.near_tenth.filter_mono hU
  have hFactor := P.eventually_pentagonFactor_of_inducibility hInduced
    (↑U : Filter ℕ) (1/100000) (by norm_num)
  have observed : ∀ᶠ n in (↑U : Filter ℕ),
      ∃ r : PentagonRoots (S n).model, r.weightSum < 53/1000 := by
    filter_upwards [hFee, hFactor] with n hf hfactor
    have hscore := hLight (P.paddedExample n) hf
    have positive : 0 < (P.paddedExample n).meanPentagonScore (53/1000) := by
      rw [meanPentagonScore_53_identity]
      linarith only [hscore, hfactor, hCeiling]
    obtain ⟨r, hr⟩ := light_root_of_positive_score (P.paddedExample n) (by norm_num) positive
    have hr' : r.weightSum < 53/1000 := hr
    exact ⟨r.unpad (hs := P.unit_interval n), (r.unpad_weightSum_le (hs := P.unit_interval n)).trans_lt hr'⟩
  exact observed.frequently.filter_mono hU

end Jacobson.CappedLimit

namespace Jacobson.Manuscript

open Filter Set MomentLimit FiniteModel StationaryReduction StationaryDegree CappedLimit
open EffectiveSupport EffectiveSupport.Sampling
open scoped Topology NNReal

theorem asymptotic_of_relaxed_numerical_bounds_fixed_anchor {ceiling : ℝ}
    (hCeiling : ceiling ≤ 387/10000)
    (hRoot : Certificate.UniversalLower.RootedValuesMatch)
    (hUniversal : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      E.model.weightVariance ≤ 393/100000)
    (hStationary : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (∀ x, 0 < E.model.vertexMass x →
        CertificateRows (E.model.rowFee .red x) (E.model.rowFee .blue x)) →
      E.model.weightVariance ≤ 176/100000)
    (hLight : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (2184949338239110349 : ℝ)/120000000000000000000 ≤ E.meanPentagonScore (1/10))
    (hInduced : Pentagon.FiniteInducibilityBound ceiling) : JacobsonAsymptotic := by
  apply Rounding.asymptotic_iff_fractional.mpr
  obtain ⟨t, θ, htpos, htle, _, hfloor, hequiv, S, price, hstation, hlim⟩ :=
    balanced_stationary_capped_sequence_oriented
  apply hequiv.mpr
  by_contra htne
  have ht := lt_of_le_of_ne htle htne
  have hBase : ∀ E : Example, (∀ c, E.model.fee c = baseCost) → False := by
    intro E hFees
    exact Certificate.UniversalLower.no_model_at_target_of_values hRoot E.model hFees
  have htbase := baseCost_le_of_no_exact_base_model hlim.fst_nhds hBase
  obtain ⟨P⟩ := SequencePadding.exists_of_fee_limit ht hlim.fst_nhds
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hPrice (n : ℕ) : price n ≤ 1/2 := (hstation n).1.2
  have hRow (n : ℕ) : RowStationary (S n).model (price n) := (hstation n).2.1
  have hPrice' (n : ℕ) : price n < 1 := (hPrice n).trans_lt (by norm_num)
  obtain ⟨D⟩ := exists_cappedSequenceLaws U hU S price hPrice' (fun n => (hstation n).2.2)
  have hUniversal' : θ ≤ a₀ → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 393/100000 + ε := by
    intro _ ε hε
    filter_upwards [P.near_tenth.filter_mono hU] with n hf
    exact (hUniversal (P.paddedExample n) hf).trans (le_add_of_nonneg_right hε.le)
  have hStationary' : a₀ < θ → θ ≤ 2491/5000 → ∀ ε > 0, ∀ᶠ n in (↑U : Filter ℕ),
      (P.model n).weightVariance ≤ 176/100000 + ε := by
    intro hθ _ ε hε
    have hθ' : θ ≤ (1/2 : ℝ) := le_of_tendsto' hlim.snd_nhds hPrice
    have hRows := eventually_certificate_degree_rows P hlim hRow ⟨hθ.le, hθ'⟩ ⟨htbase, ht.le⟩
    filter_upwards [P.near_tenth.filter_mono hU, hRows.filter_mono hU] with n hf h
    exact (hStationary (P.paddedExample n) hf h).trans (le_add_of_nonneg_right hε.le)
  let t' : ℝ≥0 := ⟨t, (by norm_num : (0 : ℝ) ≤ 1/24).trans htpos⟩
  have hθ := theta_gt_4982_of_relaxed_variance (t := t') D P hU hlim htbase ht.le
    (fun v hv => hfloor v (subset_closure hv)) hUniversal' hStationary'
  obtain ⟨n, label, hMass, hWrong, hRed, hBlue⟩ :=
    exists_partition_of_large_price_and_light_roots hlim hPrice hRow hθ htbase ht
      (frequently_light_of_numerical_bounds P U hU hCeiling hLight hInduced)
  have hPack := weighted_near_template_exclusion_of_finite_packing Pentagon.nearTemplatePacking_004
  exact (max_lt hRed hBlue).not_ge (hPack (S n) label hMass hWrong)

#print axioms asymptotic_of_relaxed_numerical_bounds_fixed_anchor

end Jacobson.Manuscript
