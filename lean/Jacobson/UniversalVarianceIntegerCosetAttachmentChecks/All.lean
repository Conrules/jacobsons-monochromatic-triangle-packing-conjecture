import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks000
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks001
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.Checks002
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
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle028
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle032
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle036
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle040
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle044
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle048
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle052
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle056
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle060
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle064
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle068
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle072
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle076
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle080
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle084
import Jacobson.UniversalVarianceIntegerCosetAttachmentChecks.MoveBundle088
import Jacobson.CertificateAttachmentMoveSemantics

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open Jacobson.Certificate.RootNumerics


namespace Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment

theorem checked00_0 :
    move00_0.checkRows table00_0 (List.range (2^table00_0.layout.left.length)) = true := by
  rw [show List.range (2^table00_0.layout.left.length) =
      List.range' 0 8 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked00_0_00, Bool.and_self]

theorem value00_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move00_0.edges (table00_0.atMask
      (extract m move00_0.edges.toList))) = polynomialValue w (table00_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked00_0 m w

theorem checked00_1 :
    move00_1.checkRows table00_1 (List.range (2^table00_1.layout.left.length)) = true := by
  rw [show List.range (2^table00_1.layout.left.length) =
      List.range' 0 8 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked00_1_00, Bool.and_self]

theorem value00_1 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move00_1.edges (table00_1.atMask
      (extract m move00_1.edges.toList))) = polynomialValue w (table00_1.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked00_1 m w

theorem checked00_2 :
    move00_2.checkRows table00_2 (List.range (2^table00_2.layout.left.length)) = true := by
  rw [show List.range (2^table00_2.layout.left.length) =
      List.range' 0 8 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked00_2_00, Bool.and_self]

theorem value00_2 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move00_2.edges (table00_2.atMask
      (extract m move00_2.edges.toList))) = polynomialValue w (table00_2.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked00_2 m w

theorem checked01_0 :
    move01_0.checkRows table01_0 (List.range (2^table01_0.layout.left.length)) = true := by
  rw [show List.range (2^table01_0.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked01_0_00, checked01_0_03, checked01_0_06, checked01_0_09, checked01_0_12, checked01_0_15, checked01_0_18, checked01_0_21, checked01_0_24, checked01_0_27, checked01_0_30, Bool.and_self]

theorem value01_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move01_0.edges (table01_0.atMask
      (extract m move01_0.edges.toList))) = polynomialValue w (table01_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked01_0 m w

theorem checked01_1 :
    move01_1.checkRows table01_1 (List.range (2^table01_1.layout.left.length)) = true := by
  rw [show List.range (2^table01_1.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked01_1_00, checked01_1_03, checked01_1_06, checked01_1_09, checked01_1_12, checked01_1_15, checked01_1_18, checked01_1_21, checked01_1_24, checked01_1_27, checked01_1_30, Bool.and_self]

theorem value01_1 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move01_1.edges (table01_1.atMask
      (extract m move01_1.edges.toList))) = polynomialValue w (table01_1.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked01_1 m w

theorem checked02_0 :
    move02_0.checkRows table02_0 (List.range (2^table02_0.layout.left.length)) = true := by
  rw [show List.range (2^table02_0.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked02_0_00, checked02_0_03, checked02_0_06, checked02_0_09, checked02_0_12, checked02_0_15, checked02_0_18, checked02_0_21, checked02_0_24, checked02_0_27, checked02_0_30, Bool.and_self]

theorem value02_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move02_0.edges (table02_0.atMask
      (extract m move02_0.edges.toList))) = polynomialValue w (table02_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked02_0 m w

theorem checked02_1 :
    move02_1.checkRows table02_1 (List.range (2^table02_1.layout.left.length)) = true := by
  rw [show List.range (2^table02_1.layout.left.length) =
      List.range' 0 3 ++ List.range' 3 3 ++ List.range' 6 3 ++ List.range' 9 3 ++ List.range' 12 3 ++ List.range' 15 3 ++ List.range' 18 3 ++ List.range' 21 3 ++ List.range' 24 3 ++ List.range' 27 3 ++ List.range' 30 2 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked02_1_00, checked02_1_03, checked02_1_06, checked02_1_09, checked02_1_12, checked02_1_15, checked02_1_18, checked02_1_21, checked02_1_24, checked02_1_27, checked02_1_30, Bool.and_self]

theorem value02_1 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move02_1.edges (table02_1.atMask
      (extract m move02_1.edges.toList))) = polynomialValue w (table02_1.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked02_1 m w

theorem checked03_0 :
    move03_0.checkRows table03_0 (List.range (2^table03_0.layout.left.length)) = true := by
  rw [show List.range (2^table03_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked03_0_00, checked03_0_04, checked03_0_08, checked03_0_12, Bool.and_self]

theorem value03_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move03_0.edges (table03_0.atMask
      (extract m move03_0.edges.toList))) = polynomialValue w (table03_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked03_0 m w

theorem checked04_0 :
    move04_0.checkRows table04_0 (List.range (2^table04_0.layout.left.length)) = true := by
  rw [show List.range (2^table04_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked04_0_00, checked04_0_04, checked04_0_08, checked04_0_12, Bool.and_self]

theorem value04_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move04_0.edges (table04_0.atMask
      (extract m move04_0.edges.toList))) = polynomialValue w (table04_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked04_0 m w

theorem checked05_0 :
    move05_0.checkRows table05_0 (List.range (2^table05_0.layout.left.length)) = true := by
  rw [show List.range (2^table05_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked05_0_00, checked05_0_04, checked05_0_08, checked05_0_12, Bool.and_self]

theorem value05_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move05_0.edges (table05_0.atMask
      (extract m move05_0.edges.toList))) = polynomialValue w (table05_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked05_0 m w

theorem checked06_0 :
    move06_0.checkRows table06_0 (List.range (2^table06_0.layout.left.length)) = true := by
  rw [show List.range (2^table06_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked06_0_00, checked06_0_04, checked06_0_08, checked06_0_12, Bool.and_self]

theorem value06_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move06_0.edges (table06_0.atMask
      (extract m move06_0.edges.toList))) = polynomialValue w (table06_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked06_0 m w

theorem checked07_0 :
    move07_0.checkRows table07_0 (List.range (2^table07_0.layout.left.length)) = true := by
  rw [show List.range (2^table07_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked07_0_00, checked07_0_04, checked07_0_08, checked07_0_12, Bool.and_self]

theorem value07_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move07_0.edges (table07_0.atMask
      (extract m move07_0.edges.toList))) = polynomialValue w (table07_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked07_0 m w

theorem checked08_0 :
    move08_0.checkRows table08_0 (List.range (2^table08_0.layout.left.length)) = true := by
  rw [show List.range (2^table08_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked08_0_00, checked08_0_04, checked08_0_08, checked08_0_12, Bool.and_self]

theorem value08_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move08_0.edges (table08_0.atMask
      (extract m move08_0.edges.toList))) = polynomialValue w (table08_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked08_0 m w

theorem checked09_0 :
    move09_0.checkRows table09_0 (List.range (2^table09_0.layout.left.length)) = true := by
  rw [show List.range (2^table09_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked09_0_00, checked09_0_04, checked09_0_08, checked09_0_12, Bool.and_self]

theorem value09_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move09_0.edges (table09_0.atMask
      (extract m move09_0.edges.toList))) = polynomialValue w (table09_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked09_0 m w

theorem checked10_0 :
    move10_0.checkRows table10_0 (List.range (2^table10_0.layout.left.length)) = true := by
  rw [show List.range (2^table10_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked10_0_00, checked10_0_04, checked10_0_08, checked10_0_12, Bool.and_self]

theorem value10_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move10_0.edges (table10_0.atMask
      (extract m move10_0.edges.toList))) = polynomialValue w (table10_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked10_0 m w

theorem checked11_0 :
    move11_0.checkRows table11_0 (List.range (2^table11_0.layout.left.length)) = true := by
  rw [show List.range (2^table11_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked11_0_00, checked11_0_04, checked11_0_08, checked11_0_12, Bool.and_self]

theorem value11_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move11_0.edges (table11_0.atMask
      (extract m move11_0.edges.toList))) = polynomialValue w (table11_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked11_0 m w

theorem checked12_0 :
    move12_0.checkRows table12_0 (List.range (2^table12_0.layout.left.length)) = true := by
  rw [show List.range (2^table12_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked12_0_00, checked12_0_04, checked12_0_08, checked12_0_12, Bool.and_self]

theorem value12_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move12_0.edges (table12_0.atMask
      (extract m move12_0.edges.toList))) = polynomialValue w (table12_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked12_0 m w

theorem checked13_0 :
    move13_0.checkRows table13_0 (List.range (2^table13_0.layout.left.length)) = true := by
  rw [show List.range (2^table13_0.layout.left.length) =
      List.range' 0 4 ++ List.range' 4 4 ++ List.range' 8 4 ++ List.range' 12 4 by decide +kernel]
  simp only [AttachmentMove.checkRows_append, checked13_0_00, checked13_0_04, checked13_0_08, checked13_0_12, Bool.and_self]

theorem value13_0 (m : Nat) (w : Nat → Real) :
    polynomialValue w (relabel move13_0.edges (table13_0.atMask
      (extract m move13_0.edges.toList))) = polynomialValue w (table13_0.atMask m) :=
  attachment_move_value _ _ (by decide +kernel) checked13_0 m w

end Jacobson.Certificate.UniversalVarianceIntegerCoset.Attachment
