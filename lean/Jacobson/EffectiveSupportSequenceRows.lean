
import Jacobson.EffectiveSupportDegreeObservations
import Jacobson.EffectiveSupportGeometryRows
import Jacobson.EffectiveSupportScreeningVariance
import Jacobson.EffectiveSupportPentagonInducibility

/-! Conditions under which the polynomial rows of the stationary certificate
are valid on one finite padded sequence. -/
namespace Jacobson.EffectiveSupport.Sampling.SequencePadding

open Filter FlagSampling MomentLimit StationaryReduction StationaryDegree FiniteModel
open scoped Topology

structure StationaryCertificateRows (E : Example) : Prop where
  fees : ∀ c, E.model.fee c = 1/10
  lowerVariance : 1/75200 ≤ E.model.weightVariance
  geometry : ∀ r : PentagonRoots E.model, ∀ test : ℝ, 0 ≤ test →
    expect E.model.vertexMass (fun x => test*r.geometryRow x) ≤ 0 ∧
    expect E.model.vertexMass (fun x => test*r.normalizedGeometryRow x) ≤ 0 ∧
    expect E.model.vertexMass (fun x => test*r.conflictGeometryRow x) ≤ 0
  degree : ∀ x, 0 < E.model.vertexMass x →
    CertificateRows (E.model.rowFee .red x) (E.model.rowFee .blue x)

theorem eventually_weightVariance_lower {S : ℕ → Example}
    (P : SequencePadding S) {t : ℝ}
    (hlim : Tendsto (fun n => (S n).model.bothFees) atTop (𝓝 (t,t))) (ht : t < 1/10) :
    ∀ᶠ n in atTop, 1/75200 ≤ (P.model n).weightVariance := by
  classical
  filter_upwards [hlim.fst_nhds.eventually_lt_const ht,hlim.snd_nhds.eventually_lt_const ht,P.near_tenth]
    with n hred hblue hpad
  have hc (c : Color) : (S n).model.fee c < 1/10 := by cases c <;> assumption
  exact Screening.variance_ge_of_padded_cheap (S n).model hc (P.parameter n) (P.unit_interval n) hpad

/-- The variance, geometry and degree conditions hold at the same indices
and with the exact two fees needed for the stationary certificate. -/
theorem eventually_stationary_certificate_rows {S : ℕ → Example} {price : ℕ → ℝ}
    (P : SequencePadding S) {t θ : ℝ}
    (hlim : Tendsto (fun n => ((S n).model.bothFees,price n)) atTop (𝓝 ((t,t),θ)))
    (hstat : ∀ n, RowStationary (S n).model (price n))
    (hθ : θ ∈ Set.Icc a₀ (1/2)) (ht₀ : c₀ ≤ t) (ht : t < 1/10) :
    ∀ᶠ n in atTop, StationaryCertificateRows (P.paddedExample n) := by
  have hGeom := P.eventually_conditional_geometry_rows hlim.fst_nhds ht Pentagon.nearTemplatePacking_0053
  have hDegrees := eventually_certificate_degree_rows P hlim hstat hθ ⟨ht₀,ht.le⟩
  filter_upwards [P.near_tenth,P.eventually_weightVariance_lower hlim.fst_nhds ht,hGeom,hDegrees]
    with n hFee hVariance hGeom hDegrees
  exact ⟨hFee,hVariance,hGeom,hDegrees⟩

/-- Ordinary finite inducibility gives the required bound on the weighted
pentagon factor at every index, so the same conclusion holds in any filter. -/
theorem eventually_pentagonFactor_of_inducibility {S : ℕ → Example}
    (P : SequencePadding S) {d : ℝ} (h : Pentagon.FiniteInducibilityBound d) (F : Filter ℕ) :
    ∀ ε > 0, ∀ᶠ n in F, (P.paddedExample n).meanPentagonFactor ≤ d+ε := by
  intro ε hε
  exact Eventually.of_forall fun n =>
    ((P.paddedExample n).meanPentagonFactor_le_of_inducibility h).trans (le_add_of_nonneg_right hε.le)

end Jacobson.EffectiveSupport.Sampling.SequencePadding
