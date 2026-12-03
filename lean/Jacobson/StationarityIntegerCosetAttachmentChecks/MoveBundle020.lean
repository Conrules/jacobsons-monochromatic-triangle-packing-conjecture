import Jacobson.StationarityIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.StationarityIntegerCoset.Attachment
theorem checked01_1_18 : move01_1.checkRows table01_1 (List.range' 18 3) = true := by decide +kernel
theorem checked01_1_21 : move01_1.checkRows table01_1 (List.range' 21 3) = true := by decide +kernel
theorem checked01_1_24 : move01_1.checkRows table01_1 (List.range' 24 3) = true := by decide +kernel
theorem checked01_1_27 : move01_1.checkRows table01_1 (List.range' 27 3) = true := by decide +kernel
end Jacobson.Certificate.StationarityIntegerCoset.Attachment
