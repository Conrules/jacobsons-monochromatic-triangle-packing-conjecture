import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
theorem checked02_1_24 : move02_1.checkRows table02_1 (List.range' 24 3) = true := by decide +kernel
theorem checked02_1_27 : move02_1.checkRows table02_1 (List.range' 27 3) = true := by decide +kernel
theorem checked02_1_30 : move02_1.checkRows table02_1 (List.range' 30 2) = true := by decide +kernel
private theorem checked03_0_00_0 : move03_0.checkRows table03_0 (List.range' 0 2) = true := by decide +kernel
private theorem checked03_0_00_1 : move03_0.checkRows table03_0 (List.range' 2 2) = true := by decide +kernel
theorem checked03_0_00 : move03_0.checkRows table03_0 (List.range' 0 4) = true := by
  rw [show List.range' 0 4 = List.range' 0 2 ++ List.range' 2 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked03_0_00_0, checked03_0_00_1, Bool.and_self]
end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
