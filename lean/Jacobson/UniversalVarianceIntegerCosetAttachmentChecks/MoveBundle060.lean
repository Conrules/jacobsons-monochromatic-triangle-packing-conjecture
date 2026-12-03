import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Moves

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false
open Jacobson.Certificate.RootNumerics
namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
private theorem checked06_0_04_0 : move06_0.checkRows table06_0 (List.range' 4 2) = true := by decide +kernel
private theorem checked06_0_04_1 : move06_0.checkRows table06_0 (List.range' 6 2) = true := by decide +kernel
theorem checked06_0_04 : move06_0.checkRows table06_0 (List.range' 4 4) = true := by
  rw [show List.range' 4 4 = List.range' 4 2 ++ List.range' 6 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked06_0_04_0, checked06_0_04_1, Bool.and_self]
private theorem checked06_0_08_0 : move06_0.checkRows table06_0 (List.range' 8 2) = true := by decide +kernel
private theorem checked06_0_08_1 : move06_0.checkRows table06_0 (List.range' 10 2) = true := by decide +kernel
theorem checked06_0_08 : move06_0.checkRows table06_0 (List.range' 8 4) = true := by
  rw [show List.range' 8 4 = List.range' 8 2 ++ List.range' 10 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked06_0_08_0, checked06_0_08_1, Bool.and_self]
private theorem checked06_0_12_0 : move06_0.checkRows table06_0 (List.range' 12 2) = true := by decide +kernel
private theorem checked06_0_12_1 : move06_0.checkRows table06_0 (List.range' 14 2) = true := by decide +kernel
theorem checked06_0_12 : move06_0.checkRows table06_0 (List.range' 12 4) = true := by
  rw [show List.range' 12 4 = List.range' 12 2 ++ List.range' 14 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked06_0_12_0, checked06_0_12_1, Bool.and_self]
private theorem checked07_0_00_0 : move07_0.checkRows table07_0 (List.range' 0 2) = true := by decide +kernel
private theorem checked07_0_00_1 : move07_0.checkRows table07_0 (List.range' 2 2) = true := by decide +kernel
theorem checked07_0_00 : move07_0.checkRows table07_0 (List.range' 0 4) = true := by
  rw [show List.range' 0 4 = List.range' 0 2 ++ List.range' 2 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked07_0_00_0, checked07_0_00_1, Bool.and_self]
end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
