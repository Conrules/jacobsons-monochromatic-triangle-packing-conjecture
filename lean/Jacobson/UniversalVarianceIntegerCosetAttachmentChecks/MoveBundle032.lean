import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
theorem checked02_0_21 : move02_0.checkRows table02_0 (List.range' 21 3) = true := by decide +kernel
theorem checked02_0_24 : move02_0.checkRows table02_0 (List.range' 24 3) = true := by decide +kernel
theorem checked02_0_27 : move02_0.checkRows table02_0 (List.range' 27 3) = true := by decide +kernel
theorem checked02_0_30 : move02_0.checkRows table02_0 (List.range' 30 2) = true := by decide +kernel
end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
