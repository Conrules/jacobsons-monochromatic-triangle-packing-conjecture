import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
theorem checked02_1_00 : move02_1.checkRows table02_1 (List.range' 0 3) = true := by decide +kernel
theorem checked02_1_03 : move02_1.checkRows table02_1 (List.range' 3 3) = true := by decide +kernel
theorem checked02_1_06 : move02_1.checkRows table02_1 (List.range' 6 3) = true := by decide +kernel
theorem checked02_1_09 : move02_1.checkRows table02_1 (List.range' 9 3) = true := by decide +kernel
end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
