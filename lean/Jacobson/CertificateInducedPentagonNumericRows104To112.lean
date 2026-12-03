import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host104Part00 : certificate.poseBlockScore 2927 poses000To060 = (349195296 : Int) := by decide +kernel

private theorem host104Part01 : certificate.poseBlockScore 2927 poses060To120 = (500818784 : Int) := by decide +kernel

private theorem host104Part02 : certificate.poseBlockScore 2927 poses120To180 = (78692970 : Int) := by decide +kernel

private theorem host104Part03 : certificate.poseBlockScore 2927 poses180To240 = (-563917528 : Int) := by decide +kernel

private theorem host104Part04 : certificate.poseBlockScore 2927 poses240To300 = (78692970 : Int) := by decide +kernel

private theorem host104Part05 : certificate.poseBlockScore 2927 poses300To360 = (-563917528 : Int) := by decide +kernel

private theorem host104Part06 : certificate.poseBlockScore 2927 poses360To420 = (-289784668 : Int) := by decide +kernel

private theorem host104Part07 : certificate.poseBlockScore 2927 poses420To480 = (-90238244 : Int) := by decide +kernel

private theorem host104Part08 : certificate.poseBlockScore 2927 poses480To540 = (-680313848 : Int) := by decide +kernel

private theorem host104Part09 : certificate.poseBlockScore 2927 poses540To600 = (-286499196 : Int) := by decide +kernel

private theorem host104Part10 : certificate.poseBlockScore 2927 poses600To660 = (-445940932 : Int) := by decide +kernel

private theorem host104Part11 : certificate.poseBlockScore 2927 poses660To720 = (596198540 : Int) := by decide +kernel

private theorem host104_le : certificate.rowScore 2927 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host104Part00, host104Part01, host104Part02, host104Part03, host104Part04, host104Part05, host104Part06, host104Part07, host104Part08, host104Part09, host104Part10, host104Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host105Part00 : certificate.poseBlockScore 22189 poses000To060 = (-215085436 : Int) := by decide +kernel

private theorem host105Part01 : certificate.poseBlockScore 22189 poses060To120 = (-95719688 : Int) := by decide +kernel

private theorem host105Part02 : certificate.poseBlockScore 22189 poses120To180 = (-182059560 : Int) := by decide +kernel

private theorem host105Part03 : certificate.poseBlockScore 22189 poses180To240 = (-128745564 : Int) := by decide +kernel

private theorem host105Part04 : certificate.poseBlockScore 22189 poses240To300 = (-215085436 : Int) := by decide +kernel

private theorem host105Part05 : certificate.poseBlockScore 22189 poses300To360 = (-95719688 : Int) := by decide +kernel

private theorem host105Part06 : certificate.poseBlockScore 22189 poses360To420 = (-215085436 : Int) := by decide +kernel

private theorem host105Part07 : certificate.poseBlockScore 22189 poses420To480 = (-95719688 : Int) := by decide +kernel

private theorem host105Part08 : certificate.poseBlockScore 22189 poses480To540 = (2455085404 : Int) := by decide +kernel

private theorem host105Part09 : certificate.poseBlockScore 22189 poses540To600 = (2012326796 : Int) := by decide +kernel

private theorem host105Part10 : certificate.poseBlockScore 22189 poses600To660 = (-482567172 : Int) := by decide +kernel

private theorem host105Part11 : certificate.poseBlockScore 22189 poses660To720 = (30990684 : Int) := by decide +kernel

private theorem host105_le : certificate.rowScore 22189 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host105Part00, host105Part01, host105Part02, host105Part03, host105Part04, host105Part05, host105Part06, host105Part07, host105Part08, host105Part09, host105Part10, host105Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host106Part00 : certificate.poseBlockScore 31458 poses000To060 = (-881999068 : Int) := by decide +kernel

private theorem host106Part01 : certificate.poseBlockScore 31458 poses060To120 = (-303492596 : Int) := by decide +kernel

private theorem host106Part02 : certificate.poseBlockScore 31458 poses120To180 = (1123515178 : Int) := by decide +kernel

private theorem host106Part03 : certificate.poseBlockScore 31458 poses180To240 = (-409663812 : Int) := by decide +kernel

private theorem host106Part04 : certificate.poseBlockScore 31458 poses240To300 = (677462772 : Int) := by decide +kernel

private theorem host106Part05 : certificate.poseBlockScore 31458 poses300To360 = (2010143016 : Int) := by decide +kernel

private theorem host106Part06 : certificate.poseBlockScore 31458 poses360To420 = (1299957526 : Int) := by decide +kernel

private theorem host106Part07 : certificate.poseBlockScore 31458 poses420To480 = (-444467262 : Int) := by decide +kernel

private theorem host106Part08 : certificate.poseBlockScore 31458 poses480To540 = (-818415932 : Int) := by decide +kernel

private theorem host106Part09 : certificate.poseBlockScore 31458 poses540To600 = (-194429696 : Int) := by decide +kernel

private theorem host106Part10 : certificate.poseBlockScore 31458 poses600To660 = (1237800782 : Int) := by decide +kernel

private theorem host106Part11 : certificate.poseBlockScore 31458 poses660To720 = (-523949416 : Int) := by decide +kernel

private theorem host106_le : certificate.rowScore 31458 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host106Part00, host106Part01, host106Part02, host106Part03, host106Part04, host106Part05, host106Part06, host106Part07, host106Part08, host106Part09, host106Part10, host106Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host107Part00 : certificate.poseBlockScore 19303 poses000To060 = (-462417108 : Int) := by decide +kernel

private theorem host107Part01 : certificate.poseBlockScore 19303 poses060To120 = (651508060 : Int) := by decide +kernel

private theorem host107Part02 : certificate.poseBlockScore 19303 poses120To180 = (-619160200 : Int) := by decide +kernel

private theorem host107Part03 : certificate.poseBlockScore 19303 poses180To240 = (-930242352 : Int) := by decide +kernel

private theorem host107Part04 : certificate.poseBlockScore 19303 poses240To300 = (-619160200 : Int) := by decide +kernel

private theorem host107Part05 : certificate.poseBlockScore 19303 poses300To360 = (-930242352 : Int) := by decide +kernel

private theorem host107Part06 : certificate.poseBlockScore 19303 poses360To420 = (-462417108 : Int) := by decide +kernel

private theorem host107Part07 : certificate.poseBlockScore 19303 poses420To480 = (651508060 : Int) := by decide +kernel

private theorem host107Part08 : certificate.poseBlockScore 19303 poses480To540 = (-733285916 : Int) := by decide +kernel

private theorem host107Part09 : certificate.poseBlockScore 19303 poses540To600 = (3102606212 : Int) := by decide +kernel

private theorem host107Part10 : certificate.poseBlockScore 19303 poses600To660 = (-260205692 : Int) := by decide +kernel

private theorem host107Part11 : certificate.poseBlockScore 19303 poses660To720 = (3384301964 : Int) := by decide +kernel

private theorem host107_le : certificate.rowScore 19303 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host107Part00, host107Part01, host107Part02, host107Part03, host107Part04, host107Part05, host107Part06, host107Part07, host107Part08, host107Part09, host107Part10, host107Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host108Part00 : certificate.poseBlockScore 32152 poses000To060 = (339713512 : Int) := by decide +kernel

private theorem host108Part01 : certificate.poseBlockScore 32152 poses060To120 = (387443432 : Int) := by decide +kernel

private theorem host108Part02 : certificate.poseBlockScore 32152 poses120To180 = (339713512 : Int) := by decide +kernel

private theorem host108Part03 : certificate.poseBlockScore 32152 poses180To240 = (387443432 : Int) := by decide +kernel

private theorem host108Part04 : certificate.poseBlockScore 32152 poses240To300 = (339713512 : Int) := by decide +kernel

private theorem host108Part05 : certificate.poseBlockScore 32152 poses300To360 = (387443432 : Int) := by decide +kernel

private theorem host108Part06 : certificate.poseBlockScore 32152 poses360To420 = (339713512 : Int) := by decide +kernel

private theorem host108Part07 : certificate.poseBlockScore 32152 poses420To480 = (387443432 : Int) := by decide +kernel

private theorem host108Part08 : certificate.poseBlockScore 32152 poses480To540 = (-147817608 : Int) := by decide +kernel

private theorem host108Part09 : certificate.poseBlockScore 32152 poses540To600 = (79734816 : Int) := by decide +kernel

private theorem host108Part10 : certificate.poseBlockScore 32152 poses600To660 = (-147817608 : Int) := by decide +kernel

private theorem host108Part11 : certificate.poseBlockScore 32152 poses660To720 = (79734816 : Int) := by decide +kernel

private theorem host108_le : certificate.rowScore 32152 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host108Part00, host108Part01, host108Part02, host108Part03, host108Part04, host108Part05, host108Part06, host108Part07, host108Part08, host108Part09, host108Part10, host108Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host109Part00 : certificate.poseBlockScore 6719 poses000To060 = (480278782 : Int) := by decide +kernel

private theorem host109Part01 : certificate.poseBlockScore 6719 poses060To120 = (759204922 : Int) := by decide +kernel

private theorem host109Part02 : certificate.poseBlockScore 6719 poses120To180 = (79640888 : Int) := by decide +kernel

private theorem host109Part03 : certificate.poseBlockScore 6719 poses180To240 = (90507076 : Int) := by decide +kernel

private theorem host109Part04 : certificate.poseBlockScore 6719 poses240To300 = (104715608 : Int) := by decide +kernel

private theorem host109Part05 : certificate.poseBlockScore 6719 poses300To360 = (-463190976 : Int) := by decide +kernel

private theorem host109Part06 : certificate.poseBlockScore 6719 poses360To420 = (-68701936 : Int) := by decide +kernel

private theorem host109Part07 : certificate.poseBlockScore 6719 poses420To480 = (994192000 : Int) := by decide +kernel

private theorem host109Part08 : certificate.poseBlockScore 6719 poses480To540 = (354744474 : Int) := by decide +kernel

private theorem host109Part09 : certificate.poseBlockScore 6719 poses540To600 = (271216866 : Int) := by decide +kernel

private theorem host109Part10 : certificate.poseBlockScore 6719 poses600To660 = (-22572014 : Int) := by decide +kernel

private theorem host109Part11 : certificate.poseBlockScore 6719 poses660To720 = (192719978 : Int) := by decide +kernel

private theorem host109_le : certificate.rowScore 6719 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host109Part00, host109Part01, host109Part02, host109Part03, host109Part04, host109Part05, host109Part06, host109Part07, host109Part08, host109Part09, host109Part10, host109Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host110Part00 : certificate.poseBlockScore 20731 poses000To060 = (-48630434 : Int) := by decide +kernel

private theorem host110Part01 : certificate.poseBlockScore 20731 poses060To120 = (-48630434 : Int) := by decide +kernel

private theorem host110Part02 : certificate.poseBlockScore 20731 poses120To180 = (-1067769930 : Int) := by decide +kernel

private theorem host110Part03 : certificate.poseBlockScore 20731 poses180To240 = (970509062 : Int) := by decide +kernel

private theorem host110Part04 : certificate.poseBlockScore 20731 poses240To300 = (-582759524 : Int) := by decide +kernel

private theorem host110Part05 : certificate.poseBlockScore 20731 poses300To360 = (1335921288 : Int) := by decide +kernel

private theorem host110Part06 : certificate.poseBlockScore 20731 poses360To420 = (376580882 : Int) := by decide +kernel

private theorem host110Part07 : certificate.poseBlockScore 20731 poses420To480 = (376580882 : Int) := by decide +kernel

private theorem host110Part08 : certificate.poseBlockScore 20731 poses480To540 = (970509062 : Int) := by decide +kernel

private theorem host110Part09 : certificate.poseBlockScore 20731 poses540To600 = (-1067769930 : Int) := by decide +kernel

private theorem host110Part10 : certificate.poseBlockScore 20731 poses600To660 = (1335921288 : Int) := by decide +kernel

private theorem host110Part11 : certificate.poseBlockScore 20731 poses660To720 = (-582759524 : Int) := by decide +kernel

private theorem host110_le : certificate.rowScore 20731 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host110Part00, host110Part01, host110Part02, host110Part03, host110Part04, host110Part05, host110Part06, host110Part07, host110Part08, host110Part09, host110Part10, host110Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host111Part00 : certificate.poseBlockScore 20979 poses000To060 = (284218232 : Int) := by decide +kernel

private theorem host111Part01 : certificate.poseBlockScore 20979 poses060To120 = (-26827228 : Int) := by decide +kernel

private theorem host111Part02 : certificate.poseBlockScore 20979 poses120To180 = (931297770 : Int) := by decide +kernel

private theorem host111Part03 : certificate.poseBlockScore 20979 poses180To240 = (-8138618 : Int) := by decide +kernel

private theorem host111Part04 : certificate.poseBlockScore 20979 poses240To300 = (428629956 : Int) := by decide +kernel

private theorem host111Part05 : certificate.poseBlockScore 20979 poses300To360 = (162700404 : Int) := by decide +kernel

private theorem host111Part06 : certificate.poseBlockScore 20979 poses360To420 = (81486472 : Int) := by decide +kernel

private theorem host111Part07 : certificate.poseBlockScore 20979 poses420To480 = (509843888 : Int) := by decide +kernel

private theorem host111Part08 : certificate.poseBlockScore 20979 poses480To540 = (292965556 : Int) := by decide +kernel

private theorem host111Part09 : certificate.poseBlockScore 20979 poses540To600 = (-35574552 : Int) := by decide +kernel

private theorem host111Part10 : certificate.poseBlockScore 20979 poses600To660 = (-104577544 : Int) := by decide +kernel

private theorem host111Part11 : certificate.poseBlockScore 20979 poses660To720 = (-132792824 : Int) := by decide +kernel

private theorem host111_le : certificate.rowScore 20979 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host111Part00, host111Part01, host111Part02, host111Part03, host111Part04, host111Part05, host111Part06, host111Part07, host111Part08, host111Part09, host111Part10, host111Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows104To112_checked : certificate.checkRows [2927, 22189, 31458, 19303, 32152, 6719, 20731, 20979] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host104_le
  · exact host105_le
  · exact host106_le
  · exact host107_le
  · exact host108_le
  · exact host109_le
  · exact host110_le
  · exact host111_le

end Jacobson.Certificate.InducedPentagon.Numeric
