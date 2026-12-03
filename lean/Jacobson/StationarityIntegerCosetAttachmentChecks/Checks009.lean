import Jacobson.StationarityIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics

namespace Jacobson.Certificate.StationarityIntegerCoset.Attachment

theorem checked01_0_18 : move01_0.checkRows table01_0 (List.range' 18 3) = true := by decide +kernel

end Jacobson.Certificate.StationarityIntegerCoset.Attachment
