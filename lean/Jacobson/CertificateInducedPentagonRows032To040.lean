import Jacobson.CertificateInducedPentagonData
import Jacobson.CertificateInducedPentagonFast

namespace Jacobson.Certificate.InducedPentagon

open Flags

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host032Part00 : certificate.poseBlockScore 24620 poses000To060 = (316063104 : Int) := by decide +kernel

private theorem host032Part01 : certificate.poseBlockScore 24620 poses060To120 = (-35095576 : Int) := by decide +kernel

private theorem host032Part02 : certificate.poseBlockScore 24620 poses120To180 = (498152482 : Int) := by decide +kernel

private theorem host032Part03 : certificate.poseBlockScore 24620 poses180To240 = (325781606 : Int) := by decide +kernel

private theorem host032Part04 : certificate.poseBlockScore 24620 poses240To300 = (498152482 : Int) := by decide +kernel

private theorem host032Part05 : certificate.poseBlockScore 24620 poses300To360 = (325781606 : Int) := by decide +kernel

private theorem host032Part06 : certificate.poseBlockScore 24620 poses360To420 = (316063104 : Int) := by decide +kernel

private theorem host032Part07 : certificate.poseBlockScore 24620 poses420To480 = (-35095576 : Int) := by decide +kernel

private theorem host032Part08 : certificate.poseBlockScore 24620 poses480To540 = (328326756 : Int) := by decide +kernel

private theorem host032Part09 : certificate.poseBlockScore 24620 poses540To600 = (-47359228 : Int) := by decide +kernel

private theorem host032Part10 : certificate.poseBlockScore 24620 poses600To660 = (316063104 : Int) := by decide +kernel

private theorem host032Part11 : certificate.poseBlockScore 24620 poses660To720 = (-35095576 : Int) := by decide +kernel

private theorem host032_le : certificate.rowScore 24620 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host032Part00, host032Part01, host032Part02, host032Part03, host032Part04, host032Part05, host032Part06, host032Part07, host032Part08, host032Part09, host032Part10, host032Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host033Part00 : certificate.poseBlockScore 28700 poses000To060 = (392553016 : Int) := by decide +kernel

private theorem host033Part01 : certificate.poseBlockScore 28700 poses060To120 = (-60462784 : Int) := by decide +kernel

private theorem host033Part02 : certificate.poseBlockScore 28700 poses120To180 = (322674288 : Int) := by decide +kernel

private theorem host033Part03 : certificate.poseBlockScore 28700 poses180To240 = (399376344 : Int) := by decide +kernel

private theorem host033Part04 : certificate.poseBlockScore 28700 poses240To300 = (322674288 : Int) := by decide +kernel

private theorem host033Part05 : certificate.poseBlockScore 28700 poses300To360 = (399376344 : Int) := by decide +kernel

private theorem host033Part06 : certificate.poseBlockScore 28700 poses360To420 = (392553016 : Int) := by decide +kernel

private theorem host033Part07 : certificate.poseBlockScore 28700 poses420To480 = (-60462784 : Int) := by decide +kernel

private theorem host033Part08 : certificate.poseBlockScore 28700 poses480To540 = (392553016 : Int) := by decide +kernel

private theorem host033Part09 : certificate.poseBlockScore 28700 poses540To600 = (-60462784 : Int) := by decide +kernel

private theorem host033Part10 : certificate.poseBlockScore 28700 poses600To660 = (392553016 : Int) := by decide +kernel

private theorem host033Part11 : certificate.poseBlockScore 28700 poses660To720 = (-60462784 : Int) := by decide +kernel

private theorem host033_le : certificate.rowScore 28700 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host033Part00, host033Part01, host033Part02, host033Part03, host033Part04, host033Part05, host033Part06, host033Part07, host033Part08, host033Part09, host033Part10, host033Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host034Part00 : certificate.poseBlockScore 5832 poses000To060 = (-339129444 : Int) := by decide +kernel

private theorem host034Part01 : certificate.poseBlockScore 5832 poses060To120 = (-121473408 : Int) := by decide +kernel

private theorem host034Part02 : certificate.poseBlockScore 5832 poses120To180 = (68980860 : Int) := by decide +kernel

private theorem host034Part03 : certificate.poseBlockScore 5832 poses180To240 = (194530894 : Int) := by decide +kernel

private theorem host034Part04 : certificate.poseBlockScore 5832 poses240To300 = (68980860 : Int) := by decide +kernel

private theorem host034Part05 : certificate.poseBlockScore 5832 poses300To360 = (194530894 : Int) := by decide +kernel

private theorem host034Part06 : certificate.poseBlockScore 5832 poses360To420 = (-441422520 : Int) := by decide +kernel

private theorem host034Part07 : certificate.poseBlockScore 5832 poses420To480 = (54316612 : Int) := by decide +kernel

private theorem host034Part08 : certificate.poseBlockScore 5832 poses480To540 = (461992312 : Int) := by decide +kernel

private theorem host034Part09 : certificate.poseBlockScore 5832 poses540To600 = (1500865636 : Int) := by decide +kernel

private theorem host034Part10 : certificate.poseBlockScore 5832 poses600To660 = (563278804 : Int) := by decide +kernel

private theorem host034Part11 : certificate.poseBlockScore 5832 poses660To720 = (566743876 : Int) := by decide +kernel

private theorem host034_le : certificate.rowScore 5832 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host034Part00, host034Part01, host034Part02, host034Part03, host034Part04, host034Part05, host034Part06, host034Part07, host034Part08, host034Part09, host034Part10, host034Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host035Part00 : certificate.poseBlockScore 1768 poses000To060 = (-486539684 : Int) := by decide +kernel

private theorem host035Part01 : certificate.poseBlockScore 1768 poses060To120 = (1237552624 : Int) := by decide +kernel

private theorem host035Part02 : certificate.poseBlockScore 1768 poses120To180 = (-5375698 : Int) := by decide +kernel

private theorem host035Part03 : certificate.poseBlockScore 1768 poses180To240 = (-234402632 : Int) := by decide +kernel

private theorem host035Part04 : certificate.poseBlockScore 1768 poses240To300 = (-5375698 : Int) := by decide +kernel

private theorem host035Part05 : certificate.poseBlockScore 1768 poses300To360 = (-234402632 : Int) := by decide +kernel

private theorem host035Part06 : certificate.poseBlockScore 1768 poses360To420 = (463155400 : Int) := by decide +kernel

private theorem host035Part07 : certificate.poseBlockScore 1768 poses420To480 = (471003296 : Int) := by decide +kernel

private theorem host035Part08 : certificate.poseBlockScore 1768 poses480To540 = (-719993548 : Int) := by decide +kernel

private theorem host035Part09 : certificate.poseBlockScore 1768 poses540To600 = (1339500956 : Int) := by decide +kernel

private theorem host035Part10 : certificate.poseBlockScore 1768 poses600To660 = (501352532 : Int) := by decide +kernel

private theorem host035Part11 : certificate.poseBlockScore 1768 poses660To720 = (446283944 : Int) := by decide +kernel

private theorem host035_le : certificate.rowScore 1768 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host035Part00, host035Part01, host035Part02, host035Part03, host035Part04, host035Part05, host035Part06, host035Part07, host035Part08, host035Part09, host035Part10, host035Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host036Part00 : certificate.poseBlockScore 29706 poses000To060 = (-12399748 : Int) := by decide +kernel

private theorem host036Part01 : certificate.poseBlockScore 29706 poses060To120 = (-285552964 : Int) := by decide +kernel

private theorem host036Part02 : certificate.poseBlockScore 29706 poses120To180 = (366442308 : Int) := by decide +kernel

private theorem host036Part03 : certificate.poseBlockScore 29706 poses180To240 = (540396372 : Int) := by decide +kernel

private theorem host036Part04 : certificate.poseBlockScore 29706 poses240To300 = (-12399748 : Int) := by decide +kernel

private theorem host036Part05 : certificate.poseBlockScore 29706 poses300To360 = (-285552964 : Int) := by decide +kernel

private theorem host036Part06 : certificate.poseBlockScore 29706 poses360To420 = (-634904 : Int) := by decide +kernel

private theorem host036Part07 : certificate.poseBlockScore 29706 poses420To480 = (-297317808 : Int) := by decide +kernel

private theorem host036Part08 : certificate.poseBlockScore 29706 poses480To540 = (1271421250 : Int) := by decide +kernel

private theorem host036Part09 : certificate.poseBlockScore 29706 poses540To600 = (1786155846 : Int) := by decide +kernel

private theorem host036Part10 : certificate.poseBlockScore 29706 poses600To660 = (-33959216 : Int) := by decide +kernel

private theorem host036Part11 : certificate.poseBlockScore 29706 poses660To720 = (-263993496 : Int) := by decide +kernel

private theorem host036_le : certificate.rowScore 29706 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host036Part00, host036Part01, host036Part02, host036Part03, host036Part04, host036Part05, host036Part06, host036Part07, host036Part08, host036Part09, host036Part10, host036Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host037Part00 : certificate.poseBlockScore 4653 poses000To060 = (308337296 : Int) := by decide +kernel

private theorem host037Part01 : certificate.poseBlockScore 4653 poses060To120 = (203886934 : Int) := by decide +kernel

private theorem host037Part02 : certificate.poseBlockScore 4653 poses120To180 = (-491479472 : Int) := by decide +kernel

private theorem host037Part03 : certificate.poseBlockScore 4653 poses180To240 = (241106980 : Int) := by decide +kernel

private theorem host037Part04 : certificate.poseBlockScore 4653 poses240To300 = (-305977160 : Int) := by decide +kernel

private theorem host037Part05 : certificate.poseBlockScore 4653 poses300To360 = (55604668 : Int) := by decide +kernel

private theorem host037Part06 : certificate.poseBlockScore 4653 poses360To420 = (308337296 : Int) := by decide +kernel

private theorem host037Part07 : certificate.poseBlockScore 4653 poses420To480 = (203886934 : Int) := by decide +kernel

private theorem host037Part08 : certificate.poseBlockScore 4653 poses480To540 = (-51958692 : Int) := by decide +kernel

private theorem host037Part09 : certificate.poseBlockScore 4653 poses540To600 = (744334956 : Int) := by decide +kernel

private theorem host037Part10 : certificate.poseBlockScore 4653 poses600To660 = (566105116 : Int) := by decide +kernel

private theorem host037Part11 : certificate.poseBlockScore 4653 poses660To720 = (601049228 : Int) := by decide +kernel

private theorem host037_le : certificate.rowScore 4653 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host037Part00, host037Part01, host037Part02, host037Part03, host037Part04, host037Part05, host037Part06, host037Part07, host037Part08, host037Part09, host037Part10, host037Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host038Part00 : certificate.poseBlockScore 1731 poses000To060 = (-113258476 : Int) := by decide +kernel

private theorem host038Part01 : certificate.poseBlockScore 1731 poses060To120 = (475724956 : Int) := by decide +kernel

private theorem host038Part02 : certificate.poseBlockScore 1731 poses120To180 = (-226537980 : Int) := by decide +kernel

private theorem host038Part03 : certificate.poseBlockScore 1731 poses180To240 = (313231776 : Int) := by decide +kernel

private theorem host038Part04 : certificate.poseBlockScore 1731 poses240To300 = (-226537980 : Int) := by decide +kernel

private theorem host038Part05 : certificate.poseBlockScore 1731 poses300To360 = (313231776 : Int) := by decide +kernel

private theorem host038Part06 : certificate.poseBlockScore 1731 poses360To420 = (-113258476 : Int) := by decide +kernel

private theorem host038Part07 : certificate.poseBlockScore 1731 poses420To480 = (475724956 : Int) := by decide +kernel

private theorem host038Part08 : certificate.poseBlockScore 1731 poses480To540 = (-113258476 : Int) := by decide +kernel

private theorem host038Part09 : certificate.poseBlockScore 1731 poses540To600 = (475724956 : Int) := by decide +kernel

private theorem host038Part10 : certificate.poseBlockScore 1731 poses600To660 = (769707256 : Int) := by decide +kernel

private theorem host038Part11 : certificate.poseBlockScore 1731 poses660To720 = (742052840 : Int) := by decide +kernel

private theorem host038_le : certificate.rowScore 1731 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host038Part00, host038Part01, host038Part02, host038Part03, host038Part04, host038Part05, host038Part06, host038Part07, host038Part08, host038Part09, host038Part10, host038Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host039Part00 : certificate.poseBlockScore 30992 poses000To060 = (-271810288 : Int) := by decide +kernel

private theorem host039Part01 : certificate.poseBlockScore 30992 poses060To120 = (193500444 : Int) := by decide +kernel

private theorem host039Part02 : certificate.poseBlockScore 30992 poses120To180 = (-271810288 : Int) := by decide +kernel

private theorem host039Part03 : certificate.poseBlockScore 30992 poses180To240 = (193500444 : Int) := by decide +kernel

private theorem host039Part04 : certificate.poseBlockScore 30992 poses240To300 = (-271810288 : Int) := by decide +kernel

private theorem host039Part05 : certificate.poseBlockScore 30992 poses300To360 = (193500444 : Int) := by decide +kernel

private theorem host039Part06 : certificate.poseBlockScore 30992 poses360To420 = (-242171772 : Int) := by decide +kernel

private theorem host039Part07 : certificate.poseBlockScore 30992 poses420To480 = (128230476 : Int) := by decide +kernel

private theorem host039Part08 : certificate.poseBlockScore 30992 poses480To540 = (-281603316 : Int) := by decide +kernel

private theorem host039Part09 : certificate.poseBlockScore 30992 poses540To600 = (167662020 : Int) := by decide +kernel

private theorem host039Part10 : certificate.poseBlockScore 30992 poses600To660 = (1529369808 : Int) := by decide +kernel

private theorem host039Part11 : certificate.poseBlockScore 30992 poses660To720 = (1705209780 : Int) := by decide +kernel

private theorem host039_le : certificate.rowScore 30992 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host039Part00, host039Part01, host039Part02, host039Part03, host039Part04, host039Part05, host039Part06, host039Part07, host039Part08, host039Part09, host039Part10, host039Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows032To040_checked : certificate.checkRows [24620, 28700, 5832, 1768, 29706, 4653, 1731, 30992] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host032_le
  · exact host033_le
  · exact host034_le
  · exact host035_le
  · exact host036_le
  · exact host037_le
  · exact host038_le
  · exact host039_le

end Jacobson.Certificate.InducedPentagon
