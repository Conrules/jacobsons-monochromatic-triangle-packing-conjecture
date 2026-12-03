import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked00_0_04 : move00_0.checkRows table00_0 (List.range' 4 4) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
