import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked01_1_28 : move01_1.checkRows table01_1 (List.range' 28 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
