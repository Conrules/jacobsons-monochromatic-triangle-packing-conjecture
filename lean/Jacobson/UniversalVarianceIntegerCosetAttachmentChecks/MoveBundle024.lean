import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
theorem checked01_1_30 : move01_1.checkRows table01_1 (List.range' 30 2) = true := by decide +kernel
theorem checked02_0_00 : move02_0.checkRows table02_0 (List.range' 0 3) = true := by decide +kernel
theorem checked02_0_03 : move02_0.checkRows table02_0 (List.range' 3 3) = true := by decide +kernel
theorem checked02_0_06 : move02_0.checkRows table02_0 (List.range' 6 3) = true := by decide +kernel
end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
