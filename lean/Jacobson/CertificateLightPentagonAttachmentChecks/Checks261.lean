import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked10_0_15 : move10_0.checkRows table10_0 (List.range' 15 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
