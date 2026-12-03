import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked00_1_00 : move00_1.checkRows table00_1 (List.range' 0 4) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
