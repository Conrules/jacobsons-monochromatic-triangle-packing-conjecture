import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks003
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks004
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks005
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks006
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks007
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks008
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks009
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks010
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks011
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle012
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle016
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle020
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle024

namespace Jacobson.Certificate.UniversalVariance.FeatureMoveChecks
open Jacobson.Certificate.RootNumerics
open Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option Elab.async false

theorem checked01_0 :
    move01_0.checkRows table01_0 (List.range (2^table01_0.layout.left.length)) = true := by
  rw [show List.range (2^table01_0.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked01_0_00, checked01_0_03, checked01_0_06, checked01_0_09, checked01_0_12, checked01_0_15, checked01_0_18, checked01_0_21, checked01_0_24, checked01_0_27, checked01_0_30, Bool.and_self]


theorem checked01_1 :
    move01_1.checkRows table01_1 (List.range (2^table01_1.layout.left.length)) = true := by
  rw [show List.range (2^table01_1.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked01_1_00, checked01_1_03, checked01_1_06, checked01_1_09, checked01_1_12, checked01_1_15, checked01_1_18, checked01_1_21, checked01_1_24, checked01_1_27, checked01_1_30, Bool.and_self]


#print axioms checked01_0
end Jacobson.Certificate.UniversalVariance.FeatureMoveChecks
