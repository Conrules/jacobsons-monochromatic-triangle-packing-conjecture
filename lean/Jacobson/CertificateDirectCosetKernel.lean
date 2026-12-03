import Jacobson.CertificatePackedPoseKernel
import Jacobson.CertificateRootedAttachmentPoseData
import Jacobson.CertificateRootedStateTable

namespace Jacobson.Certificate.RootNumerics.DirectCoset
open AttachmentPoses PackedPolynomial

def cap (t0 t2 t4 : List StateTable) (limit : Int) : Int :=
  72 * (representatives0.length * (t0.length * limit)) +
  8 * (representatives2.length * (t2.length * limit)) +
  2 * (representatives4.length * (t4.length * limit))

/-- One packed comparison covers the three coset sums, including their multiplicities. -/
def check (bits : Nat) (t0 t2 t4 : List StateTable) (limit : Int)
    (mask : Nat) (row : Polynomial) : Bool :=
  legal row && decide (coefficientNorm row + cap t0 t2 t4 limit < (2:Int)^bits) &&
  (encodeTerms bits row ==
    72 * encodePoseChunk bits mask (tableOriented t0) representatives0 +
    8 * encodePoseChunk bits mask (tableOriented t2) representatives2 +
    2 * encodePoseChunk bits mask (tableOriented t4) representatives4)

end Jacobson.Certificate.RootNumerics.DirectCoset
