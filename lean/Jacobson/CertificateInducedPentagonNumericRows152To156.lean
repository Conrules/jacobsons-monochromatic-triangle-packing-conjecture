import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host152Part00 : certificate.poseBlockScore 22527 poses000To060 = (618815378 : Int) := by decide +kernel

private theorem host152Part01 : certificate.poseBlockScore 22527 poses060To120 = (256282306 : Int) := by decide +kernel

private theorem host152Part02 : certificate.poseBlockScore 22527 poses120To180 = (618815378 : Int) := by decide +kernel

private theorem host152Part03 : certificate.poseBlockScore 22527 poses180To240 = (256282306 : Int) := by decide +kernel

private theorem host152Part04 : certificate.poseBlockScore 22527 poses240To300 = (176161204 : Int) := by decide +kernel

private theorem host152Part05 : certificate.poseBlockScore 22527 poses300To360 = (-112775452 : Int) := by decide +kernel

private theorem host152Part06 : certificate.poseBlockScore 22527 poses360To420 = (74334264 : Int) := by decide +kernel

private theorem host152Part07 : certificate.poseBlockScore 22527 poses420To480 = (-10948512 : Int) := by decide +kernel

private theorem host152Part08 : certificate.poseBlockScore 22527 poses480To540 = (618815378 : Int) := by decide +kernel

private theorem host152Part09 : certificate.poseBlockScore 22527 poses540To600 = (256282306 : Int) := by decide +kernel

private theorem host152Part10 : certificate.poseBlockScore 22527 poses600To660 = (-141486168 : Int) := by decide +kernel

private theorem host152Part11 : certificate.poseBlockScore 22527 poses660To720 = (161380620 : Int) := by decide +kernel

private theorem host152_le : certificate.rowScore 22527 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host152Part00, host152Part01, host152Part02, host152Part03, host152Part04, host152Part05, host152Part06, host152Part07, host152Part08, host152Part09, host152Part10, host152Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host153Part00 : certificate.poseBlockScore 30591 poses000To060 = (201716524 : Int) := by decide +kernel

private theorem host153Part01 : certificate.poseBlockScore 30591 poses060To120 = (201716524 : Int) := by decide +kernel

private theorem host153Part02 : certificate.poseBlockScore 30591 poses120To180 = (184671614 : Int) := by decide +kernel

private theorem host153Part03 : certificate.poseBlockScore 30591 poses180To240 = (306714774 : Int) := by decide +kernel

private theorem host153Part04 : certificate.poseBlockScore 30591 poses240To300 = (184671614 : Int) := by decide +kernel

private theorem host153Part05 : certificate.poseBlockScore 30591 poses300To360 = (306714774 : Int) := by decide +kernel

private theorem host153Part06 : certificate.poseBlockScore 30591 poses360To420 = (201716524 : Int) := by decide +kernel

private theorem host153Part07 : certificate.poseBlockScore 30591 poses420To480 = (201716524 : Int) := by decide +kernel

private theorem host153Part08 : certificate.poseBlockScore 30591 poses480To540 = (306714774 : Int) := by decide +kernel

private theorem host153Part09 : certificate.poseBlockScore 30591 poses540To600 = (184671614 : Int) := by decide +kernel

private theorem host153Part10 : certificate.poseBlockScore 30591 poses600To660 = (306714774 : Int) := by decide +kernel

private theorem host153Part11 : certificate.poseBlockScore 30591 poses660To720 = (184671614 : Int) := by decide +kernel

private theorem host153_le : certificate.rowScore 30591 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host153Part00, host153Part01, host153Part02, host153Part03, host153Part04, host153Part05, host153Part06, host153Part07, host153Part08, host153Part09, host153Part10, host153Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host154Part00 : certificate.poseBlockScore 32763 poses000To060 = (253043844 : Int) := by decide +kernel

private theorem host154Part01 : certificate.poseBlockScore 32763 poses060To120 = (253043844 : Int) := by decide +kernel

private theorem host154Part02 : certificate.poseBlockScore 32763 poses120To180 = (215041088 : Int) := by decide +kernel

private theorem host154Part03 : certificate.poseBlockScore 32763 poses180To240 = (224910448 : Int) := by decide +kernel

private theorem host154Part04 : certificate.poseBlockScore 32763 poses240To300 = (215041088 : Int) := by decide +kernel

private theorem host154Part05 : certificate.poseBlockScore 32763 poses300To360 = (224910448 : Int) := by decide +kernel

private theorem host154Part06 : certificate.poseBlockScore 32763 poses360To420 = (253043844 : Int) := by decide +kernel

private theorem host154Part07 : certificate.poseBlockScore 32763 poses420To480 = (253043844 : Int) := by decide +kernel

private theorem host154Part08 : certificate.poseBlockScore 32763 poses480To540 = (224910448 : Int) := by decide +kernel

private theorem host154Part09 : certificate.poseBlockScore 32763 poses540To600 = (215041088 : Int) := by decide +kernel

private theorem host154Part10 : certificate.poseBlockScore 32763 poses600To660 = (224910448 : Int) := by decide +kernel

private theorem host154Part11 : certificate.poseBlockScore 32763 poses660To720 = (215041088 : Int) := by decide +kernel

private theorem host154_le : certificate.rowScore 32763 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host154Part00, host154Part01, host154Part02, host154Part03, host154Part04, host154Part05, host154Part06, host154Part07, host154Part08, host154Part09, host154Part10, host154Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host155Part00 : certificate.poseBlockScore 32767 poses000To060 = (230921280 : Int) := by decide +kernel

private theorem host155Part01 : certificate.poseBlockScore 32767 poses060To120 = (230921280 : Int) := by decide +kernel

private theorem host155Part02 : certificate.poseBlockScore 32767 poses120To180 = (230921280 : Int) := by decide +kernel

private theorem host155Part03 : certificate.poseBlockScore 32767 poses180To240 = (230921280 : Int) := by decide +kernel

private theorem host155Part04 : certificate.poseBlockScore 32767 poses240To300 = (230921280 : Int) := by decide +kernel

private theorem host155Part05 : certificate.poseBlockScore 32767 poses300To360 = (230921280 : Int) := by decide +kernel

private theorem host155Part06 : certificate.poseBlockScore 32767 poses360To420 = (230921280 : Int) := by decide +kernel

private theorem host155Part07 : certificate.poseBlockScore 32767 poses420To480 = (230921280 : Int) := by decide +kernel

private theorem host155Part08 : certificate.poseBlockScore 32767 poses480To540 = (230921280 : Int) := by decide +kernel

private theorem host155Part09 : certificate.poseBlockScore 32767 poses540To600 = (230921280 : Int) := by decide +kernel

private theorem host155Part10 : certificate.poseBlockScore 32767 poses600To660 = (230921280 : Int) := by decide +kernel

private theorem host155Part11 : certificate.poseBlockScore 32767 poses660To720 = (230921280 : Int) := by decide +kernel

private theorem host155_le : certificate.rowScore 32767 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host155Part00, host155Part01, host155Part02, host155Part03, host155Part04, host155Part05, host155Part06, host155Part07, host155Part08, host155Part09, host155Part10, host155Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows152To156_checked : certificate.checkRows [22527, 30591, 32763, 32767] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact host152_le
  · exact host153_le
  · exact host154_le
  · exact host155_le

end Jacobson.Certificate.InducedPentagon.Numeric
