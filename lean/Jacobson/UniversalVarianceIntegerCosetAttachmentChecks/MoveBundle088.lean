import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
private theorem checked13_0_04_0 : move13_0.checkRows table13_0 (List.range' 4 2) = true := by decide +kernel
private theorem checked13_0_04_1 : move13_0.checkRows table13_0 (List.range' 6 2) = true := by decide +kernel
theorem checked13_0_04 : move13_0.checkRows table13_0 (List.range' 4 4) = true := by
  rw [show List.range' 4 4 = List.range' 4 2 ++ List.range' 6 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked13_0_04_0, checked13_0_04_1, Bool.and_self]
private theorem checked13_0_08_0 : move13_0.checkRows table13_0 (List.range' 8 2) = true := by decide +kernel
private theorem checked13_0_08_1 : move13_0.checkRows table13_0 (List.range' 10 2) = true := by decide +kernel
theorem checked13_0_08 : move13_0.checkRows table13_0 (List.range' 8 4) = true := by
  rw [show List.range' 8 4 = List.range' 8 2 ++ List.range' 10 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked13_0_08_0, checked13_0_08_1, Bool.and_self]
private theorem checked13_0_12_0 : move13_0.checkRows table13_0 (List.range' 12 2) = true := by decide +kernel
private theorem checked13_0_12_1 : move13_0.checkRows table13_0 (List.range' 14 2) = true := by decide +kernel
theorem checked13_0_12 : move13_0.checkRows table13_0 (List.range' 12 4) = true := by
  rw [show List.range' 12 4 = List.range' 12 2 ++ List.range' 14 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked13_0_12_0, checked13_0_12_1, Bool.and_self]
end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
