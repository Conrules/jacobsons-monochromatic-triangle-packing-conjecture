import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle024
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle028
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle032
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle036
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle040
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle044

namespace Jacobson.Certificate.UniversalVariance.FeatureMoveChecks
open Jacobson.Certificate.RootNumerics
open Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

theorem checked02_0 :
    move02_0.checkRows table02_0 (List.range (2^table02_0.layout.left.length)) = true := by
  rw [show List.range (2^table02_0.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked02_0_00, checked02_0_03, checked02_0_06, checked02_0_09, checked02_0_12, checked02_0_15, checked02_0_18, checked02_0_21, checked02_0_24, checked02_0_27, checked02_0_30, Bool.and_self]


theorem checked02_1 :
    move02_1.checkRows table02_1 (List.range (2^table02_1.layout.left.length)) = true := by
  rw [show List.range (2^table02_1.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked02_1_00, checked02_1_03, checked02_1_06, checked02_1_09, checked02_1_12, checked02_1_15, checked02_1_18, checked02_1_21, checked02_1_24, checked02_1_27, checked02_1_30, Bool.and_self]


#print axioms checked02_0
end Jacobson.Certificate.UniversalVariance.FeatureMoveChecks
