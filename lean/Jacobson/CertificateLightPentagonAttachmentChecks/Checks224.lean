import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked08_0_10 : move08_0.checkRows table08_0 (List.range' 10 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
