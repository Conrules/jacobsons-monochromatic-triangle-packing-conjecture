import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked11_0_12 : move11_0.checkRows table11_0 (List.range' 12 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
