import Jacobson.CertificateLightPentagonAttachmentAssembled
import Jacobson.CertificateLightPentagonAttachmentInvariance

namespace Jacobson.Certificate.LightPentagon.SourceRows

open MeasureTheory
open Jacobson.MomentLimit Jacobson.EffectiveSupport.Sampling

theorem exact_rooted_polynomials_certified : ExactRootedPolynomialReconstruction :=
  exact_rooted_polynomials_of_attachment_invariance attachment_invariance

theorem light_score_certified (S : Example)
    [Nonempty S.V] [MeasurableSpace S.V] [MeasurableSingletonClass S.V]
    (hFee : ∀ c, S.model.fee c = 1/10) :
    (2184949338239110349 : ℝ) / 120000000000000000000 ≤ S.meanPentagonScore (1/10) :=
  light_score_of_attachment_invariance S hFee attachment_invariance

#print axioms exact_rooted_polynomials_certified
#print axioms light_score_certified

end Jacobson.Certificate.LightPentagon.SourceRows
