import Jacobson.CertificateRelaxedVarianceFixedAnchor
import Jacobson.CertificateInducedPentagonUpper
import UniversalLowerCertified

/-! Apply the checked base lower bound and unrestricted pentagon upper
bound in the relaxed fixed-anchor reduction. -/
namespace Jacobson.Manuscript

open MomentLimit StationaryDegree

theorem asymptotic_of_relaxed_variance_and_light
    (hUniversal : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      E.model.weightVariance ≤ 393/100000)
    (hStationary : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (∀ x, 0 < E.model.vertexMass x →
        CertificateRows (E.model.rowFee .red x) (E.model.rowFee .blue x)) →
      E.model.weightVariance ≤ 176/100000)
    (hLight : ∀ E : Example, (∀ c, E.model.fee c = 1/10) →
      (2184949338239110349 : ℝ)/120000000000000000000 ≤ E.meanPentagonScore (1/10)) :
    JacobsonAsymptotic :=
  asymptotic_of_relaxed_numerical_bounds_fixed_anchor
    (ceiling := 387/10000) le_rfl
    Certificate.UniversalLower.rooted_values_certified hUniversal hStationary hLight
    Certificate.InducedPentagon.inducibility_upper_0387

#print axioms asymptotic_of_relaxed_variance_and_light

end Jacobson.Manuscript
