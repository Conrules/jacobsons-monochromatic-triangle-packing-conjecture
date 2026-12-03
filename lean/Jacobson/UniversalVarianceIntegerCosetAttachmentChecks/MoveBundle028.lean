import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
theorem checked02_0_09 : move02_0.checkRows table02_0 (List.range' 9 3) = true := by decide +kernel
theorem checked02_0_12 : move02_0.checkRows table02_0 (List.range' 12 3) = true := by decide +kernel
theorem checked02_0_15 : move02_0.checkRows table02_0 (List.range' 15 3) = true := by decide +kernel
theorem checked02_0_18 : move02_0.checkRows table02_0 (List.range' 18 3) = true := by decide +kernel
end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
