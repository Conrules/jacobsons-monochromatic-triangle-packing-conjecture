import Jacobson.CertificateRelaxedVarianceCertifiedInputs
import Jacobson.CertificateLightPentagonCertified

/-! The base and both light-pentagon inputs are supplied by checked certificates. -/
namespace Jacobson.Manuscript

open MomentLimit StationaryDegree MeasureTheory

theorem asymptotic_of_two_variance_bounds
    (hUniversal : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      E.model.weightVariance ≤ 393/100000)
    (hStationary : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (∀ x, 0 < E.model.vertexMass x →
        CertificateRows (E.model.rowFee .red x) (E.model.rowFee .blue x)) →
      E.model.weightVariance ≤ 176/100000) :
    JacobsonAsymptotic := by
  apply asymptotic_of_relaxed_variance_and_light hUniversal hStationary
  intro S hFee
  let : MeasurableSpace S.V := ⊤
  let : MeasurableSingletonClass S.V := ⟨fun _ => trivial⟩
  have : Nonempty S.V := by
    by_contra h
    let : IsEmpty S.V := not_nonempty_iff.mp h
    have hm := S.model.vertexMass_total
    simp at hm
  exact Certificate.LightPentagon.SourceRows.light_score_certified S hFee

#print axioms asymptotic_of_two_variance_bounds

end Jacobson.Manuscript
