import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked09_0_14 : move09_0.checkRows table09_0 (List.range' 14 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
