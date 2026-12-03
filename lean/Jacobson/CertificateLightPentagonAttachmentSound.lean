import Jacobson.CertificateLightPentagonAttachmentTables
import Jacobson.CertificateLightPentagonRootedHostSound
import Jacobson.CertificateRootedAttachmentHostSound

namespace Jacobson.Certificate.LightPentagon.SourceRows

open Flags Local Orbits RootNumerics RootNumerics.AttachmentPoses
open RootNumerics.PoseCompression AttachmentData NumericalData

def AttachmentInvariance : Prop :=
  (∀ h ∈ subgroup0, Symmetric tables0 h) ∧
  (∀ h ∈ subgroup2, Symmetric tables2 h) ∧
  (∀ h ∈ subgroup4, Symmetric tables4 h)

theorem rooted_host_from_attachment_parts (invariant : AttachmentInvariance)
    (host : RawHost) (parts0 parts2 parts4 : List Polynomial) (expected : Polynomial)
    (check0 : PackedParts tables0 88 host.mask (2^77) partition0 parts0)
    (check2 : PackedParts tables2 88 host.mask (2^77) partition2 parts2)
    (check4 : PackedParts tables4 88 host.mask (2^77) partition4 parts4)
    (sum_checked : PackedPolynomial.matchesPacked 96 expected
      (PackedPolynomial.weightedAttachmentParts parts0 parts2 parts4) = true)
    (anchor : PackedPolynomial.matchesPacked 96 (rawHostPolynomial host) expected = true)
    (weight : Nat → ℝ) :
    polynomialValue weight (rawHostPolynomial host) =
      polynomialValue weight (rootedHostPolynomial rootedFamilies host.mask) := by
  have checked := weightedAttachment_check_value tables0 tables2 tables4 88 96 host.mask
    (2^77) (by positivity) (by rw [← tables_split]; exact Preview.tables_bounded)
    invariant.1 invariant.2.1 invariant.2.2 parts0 parts2 parts4 expected
    check0 check2 check4 sum_checked weight
  rw [← tables_split] at checked
  exact (PackedPolynomial.sound 96 _ _ weight anchor).trans
    (checked.trans (table_rooted_value host.mask weight))

#print axioms rooted_host_from_attachment_parts

end Jacobson.Certificate.LightPentagon.SourceRows
