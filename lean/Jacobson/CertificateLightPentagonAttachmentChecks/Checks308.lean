import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked13_0_14 : move13_0.checkRows table13_0 (List.range' 14 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
