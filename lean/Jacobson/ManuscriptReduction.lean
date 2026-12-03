
import Jacobson.CertificateUniversalLowerIntegralBound
import Jacobson.EffectiveSupportFinalReduction
import Jacobson.EffectiveSupportSequenceRows

/-! The remaining inputs to the manuscript's asymptotic theorem. The
local packing theorem and the transfer to integer packings are used here as
proved results. -/
namespace Jacobson.Manuscript

open Filter MomentLimit FiniteModel StationaryReduction CappedLimit
open EffectiveSupport EffectiveSupport.Sampling
open scoped Topology

abbrev PaddedObservationsAt (ceiling : ℝ) : Prop :=
  ∀ (S : ℕ → Example) (price : ℕ → ℝ) (t θ : ℝ) (P : SequencePadding S)
      (U : Ultrafilter ℕ), (↑U : Filter ℕ) ≤ atTop →
    Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)) →
    (∀ n, price n ∈ Set.Ioc (0:ℝ) (1/2) ∧ RowStationary (S n).model (price n) ∧
      CappedReduction.EdgeCapped (S n).model (price n)) →
    baseCost ≤ t → t < 1/10 →
    (∀ v ∈ closure attainable, t ≤ max v.1 v.2) →
    PaddedExclusionObservations P U θ ceiling

abbrev PaddedObservations : Prop := PaddedObservationsAt (1/26)

theorem fractional_of_value_certificate_inputs_at {ceiling : ℝ}
    (hCeiling : ceiling ≤ 387/10000)
    (hRoot : Certificate.UniversalLower.RootedValuesMatch)
    (hObs : PaddedObservationsAt ceiling) : FractionalJacobsonLowerBound := by
  apply fractional_jacobson_of_padded_exclusion_with_ceiling hCeiling _ hObs
    (weighted_near_template_exclusion_of_finite_packing Pentagon.nearTemplatePacking_004)
  intro E hFee
  exact Certificate.UniversalLower.no_model_at_target_of_values hRoot E.model hFee

theorem asymptotic_of_value_certificate_inputs_at {ceiling : ℝ}
    (hCeiling : ceiling ≤ 387/10000)
    (hRoot : Certificate.UniversalLower.RootedValuesMatch)
    (hObs : PaddedObservationsAt ceiling) : JacobsonAsymptotic :=
  Rounding.asymptotic_iff_fractional.mpr
    (fractional_of_value_certificate_inputs_at hCeiling hRoot hObs)

theorem fractional_of_value_certificate_inputs
    (hRoot : Certificate.UniversalLower.RootedValuesMatch)
    (hObs : PaddedObservations) : FractionalJacobsonLowerBound :=
  fractional_of_value_certificate_inputs_at (by norm_num) hRoot hObs

theorem asymptotic_of_value_certificate_inputs
    (hRoot : Certificate.UniversalLower.RootedValuesMatch)
    (hObs : PaddedObservations) : JacobsonAsymptotic :=
  Rounding.asymptotic_iff_fractional.mpr (fractional_of_value_certificate_inputs hRoot hObs)

theorem fractional_of_certificate_inputs
    (hRoot : Certificate.UniversalLower.RootedCoefficientsMatch)
    (hObs : PaddedObservations) : FractionalJacobsonLowerBound :=
  fractional_of_value_certificate_inputs hRoot.valuesMatch hObs

theorem asymptotic_of_certificate_inputs
    (hRoot : Certificate.UniversalLower.RootedCoefficientsMatch)
    (hObs : PaddedObservations) : JacobsonAsymptotic :=
  asymptotic_of_value_certificate_inputs hRoot.valuesMatch hObs

/-- Each scalar certificate has the finite-model statement supplied by its
actual objective. The stationarity hypotheses are derived on the same
padded models, and finite pentagon inducibility supplies the factor bound. -/
theorem paddedObservations_of_numerical_bounds_at {ceiling : ℝ}
    (hUniversal : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      E.model.weightVariance ≤ 3297/1000000)
    (hDensity : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (32347:ℝ)/1000000 ≤ E.meanPentagonDensity)
    (hStationary : ∀ E : Example, SequencePadding.StationaryCertificateRows E →
      (32347:ℝ)/1000000 ≤ E.meanPentagonDensity → E.model.weightVariance ≤ 219/125000)
    (hLight : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (2184949338239110349:ℝ)/120000000000000000000 ≤ E.meanPentagonScore (1/10))
    (hInduced : Pentagon.FiniteInducibilityBound ceiling) :
    PaddedObservationsAt ceiling := by
  intro S price t θ P U hU hlim hstat ht₀ ht _
  have hFee := P.near_tenth.filter_mono hU
  refine ⟨?_,?_,?_,P.eventually_pentagonFactor_of_inducibility hInduced (↑U : Filter ℕ)⟩
  · intro ε hε
    filter_upwards [hFee] with n hf
    exact (hUniversal (P.paddedExample n) hf).trans (le_add_of_nonneg_right hε.le)
  · intro hθ ε hε
    have hθ' : θ ≤ (1/2:ℝ) :=
      le_of_tendsto' hlim.snd_nhds fun n => (hstat n).1.2
    have hs := P.eventually_stationary_certificate_rows hlim (fun n => (hstat n).2.1)
      ⟨hθ.le,hθ'⟩ ht₀ ht
    filter_upwards [hFee,hs.filter_mono hU] with n hf hn
    exact (hStationary (P.paddedExample n) hn (hDensity (P.paddedExample n) hf)).trans
      (le_add_of_nonneg_right hε.le)
  · intro ε hε
    filter_upwards [hFee] with n hf
    exact (sub_le_self _ hε.le).trans (hLight (P.paddedExample n) hf)

theorem paddedObservations_of_numerical_bounds
    (hUniversal : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      E.model.weightVariance ≤ 3297/1000000)
    (hDensity : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (32347:ℝ)/1000000 ≤ E.meanPentagonDensity)
    (hStationary : ∀ E : Example, SequencePadding.StationaryCertificateRows E →
      (32347:ℝ)/1000000 ≤ E.meanPentagonDensity → E.model.weightVariance ≤ 219/125000)
    (hLight : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (2184949338239110349:ℝ)/120000000000000000000 ≤ E.meanPentagonScore (1/10))
    (hInduced : Pentagon.FiniteInducibilityBound (1/26)) :
    PaddedObservations :=
  paddedObservations_of_numerical_bounds_at hUniversal hDensity hStationary hLight hInduced

end Jacobson.Manuscript
