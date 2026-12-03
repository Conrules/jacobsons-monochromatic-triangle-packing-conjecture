import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked04_0_15 : move04_0.checkRows table04_0 (List.range' 15 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
