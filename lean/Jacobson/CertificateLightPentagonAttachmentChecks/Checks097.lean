import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked02_0_27 : move02_0.checkRows table02_0 (List.range' 27 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
