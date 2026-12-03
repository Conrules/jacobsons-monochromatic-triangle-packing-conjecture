import Jacobson.CertificateLightPentagonAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.LightPentagon.Attachment

theorem checked06_0_13 : move06_0.checkRows table06_0 (List.range' 13 1) = true := by decide +kernel

end Jacobson.Certificate.LightPentagon.Attachment
