import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked03_0_13 : move03_0.checkRows table03_0 (List.range' 13 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
