import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked01_0_25 : move01_0.checkRows table01_0 (List.range' 25 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
