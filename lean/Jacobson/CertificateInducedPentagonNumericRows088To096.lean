import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host088Part00 : certificate.poseBlockScore 31394 poses000To060 = (-847146400 : Int) := by decide +kernel

private theorem host088Part01 : certificate.poseBlockScore 31394 poses060To120 = (-222113504 : Int) := by decide +kernel

private theorem host088Part02 : certificate.poseBlockScore 31394 poses120To180 = (1343660322 : Int) := by decide +kernel

private theorem host088Part03 : certificate.poseBlockScore 31394 poses180To240 = (-164869676 : Int) := by decide +kernel

private theorem host088Part04 : certificate.poseBlockScore 31394 poses240To300 = (1080964436 : Int) := by decide +kernel

private theorem host088Part05 : certificate.poseBlockScore 31394 poses300To360 = (2150308422 : Int) := by decide +kernel

private theorem host088Part06 : certificate.poseBlockScore 31394 poses360To420 = (1518199602 : Int) := by decide +kernel

private theorem host088Part07 : certificate.poseBlockScore 31394 poses420To480 = (-428657692 : Int) := by decide +kernel

private theorem host088Part08 : certificate.poseBlockScore 31394 poses480To540 = (-1541424036 : Int) := by decide +kernel

private theorem host088Part09 : certificate.poseBlockScore 31394 poses540To600 = (-1205948816 : Int) := by decide +kernel

private theorem host088Part10 : certificate.poseBlockScore 31394 poses600To660 = (1710963024 : Int) := by decide +kernel

private theorem host088Part11 : certificate.poseBlockScore 31394 poses660To720 = (-621421114 : Int) := by decide +kernel

private theorem host088_le : certificate.rowScore 31394 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host088Part00, host088Part01, host088Part02, host088Part03, host088Part04, host088Part05, host088Part06, host088Part07, host088Part08, host088Part09, host088Part10, host088Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host089Part00 : certificate.poseBlockScore 17015 poses000To060 = (-1426654768 : Int) := by decide +kernel

private theorem host089Part01 : certificate.poseBlockScore 17015 poses060To120 = (3699428914 : Int) := by decide +kernel

private theorem host089Part02 : certificate.poseBlockScore 17015 poses120To180 = (-252631716 : Int) := by decide +kernel

private theorem host089Part03 : certificate.poseBlockScore 17015 poses180To240 = (-216996484 : Int) := by decide +kernel

private theorem host089Part04 : certificate.poseBlockScore 17015 poses240To300 = (-252631716 : Int) := by decide +kernel

private theorem host089Part05 : certificate.poseBlockScore 17015 poses300To360 = (-216996484 : Int) := by decide +kernel

private theorem host089Part06 : certificate.poseBlockScore 17015 poses360To420 = (-50930992 : Int) := by decide +kernel

private theorem host089Part07 : certificate.poseBlockScore 17015 poses420To480 = (-418697208 : Int) := by decide +kernel

private theorem host089Part08 : certificate.poseBlockScore 17015 poses480To540 = (283545480 : Int) := by decide +kernel

private theorem host089Part09 : certificate.poseBlockScore 17015 poses540To600 = (-960261492 : Int) := by decide +kernel

private theorem host089Part10 : certificate.poseBlockScore 17015 poses600To660 = (-989596992 : Int) := by decide +kernel

private theorem host089Part11 : certificate.poseBlockScore 17015 poses660To720 = (3575125974 : Int) := by decide +kernel

private theorem host089_le : certificate.rowScore 17015 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host089Part00, host089Part01, host089Part02, host089Part03, host089Part04, host089Part05, host089Part06, host089Part07, host089Part08, host089Part09, host089Part10, host089Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host090Part00 : certificate.poseBlockScore 11083 poses000To060 = (-580037004 : Int) := by decide +kernel

private theorem host090Part01 : certificate.poseBlockScore 11083 poses060To120 = (3589150668 : Int) := by decide +kernel

private theorem host090Part02 : certificate.poseBlockScore 11083 poses120To180 = (-801328548 : Int) := by decide +kernel

private theorem host090Part03 : certificate.poseBlockScore 11083 poses180To240 = (-723971604 : Int) := by decide +kernel

private theorem host090Part04 : certificate.poseBlockScore 11083 poses240To300 = (-801328548 : Int) := by decide +kernel

private theorem host090Part05 : certificate.poseBlockScore 11083 poses300To360 = (-723971604 : Int) := by decide +kernel

private theorem host090Part06 : certificate.poseBlockScore 11083 poses360To420 = (-323235400 : Int) := by decide +kernel

private theorem host090Part07 : certificate.poseBlockScore 11083 poses420To480 = (535788000 : Int) := by decide +kernel

private theorem host090Part08 : certificate.poseBlockScore 11083 poses480To540 = (-716062696 : Int) := by decide +kernel

private theorem host090Part09 : certificate.poseBlockScore 11083 poses540To600 = (3104005048 : Int) := by decide +kernel

private theorem host090Part10 : certificate.poseBlockScore 11083 poses600To660 = (-441968348 : Int) := by decide +kernel

private theorem host090Part11 : certificate.poseBlockScore 11083 poses660To720 = (654520948 : Int) := by decide +kernel

private theorem host090_le : certificate.rowScore 11083 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host090Part00, host090Part01, host090Part02, host090Part03, host090Part04, host090Part05, host090Part06, host090Part07, host090Part08, host090Part09, host090Part10, host090Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host091Part00 : certificate.poseBlockScore 22232 poses000To060 = (-307832980 : Int) := by decide +kernel

private theorem host091Part01 : certificate.poseBlockScore 22232 poses060To120 = (42398872 : Int) := by decide +kernel

private theorem host091Part02 : certificate.poseBlockScore 22232 poses120To180 = (65428054 : Int) := by decide +kernel

private theorem host091Part03 : certificate.poseBlockScore 22232 poses180To240 = (243810062 : Int) := by decide +kernel

private theorem host091Part04 : certificate.poseBlockScore 22232 poses240To300 = (65428054 : Int) := by decide +kernel

private theorem host091Part05 : certificate.poseBlockScore 22232 poses300To360 = (243810062 : Int) := by decide +kernel

private theorem host091Part06 : certificate.poseBlockScore 22232 poses360To420 = (-987552588 : Int) := by decide +kernel

private theorem host091Part07 : certificate.poseBlockScore 22232 poses420To480 = (89778156 : Int) := by decide +kernel

private theorem host091Part08 : certificate.poseBlockScore 22232 poses480To540 = (2234267448 : Int) := by decide +kernel

private theorem host091Part09 : certificate.poseBlockScore 22232 poses540To600 = (1348095476 : Int) := by decide +kernel

private theorem host091Part10 : certificate.poseBlockScore 22232 poses600To660 = (-307832980 : Int) := by decide +kernel

private theorem host091Part11 : certificate.poseBlockScore 22232 poses660To720 = (42398872 : Int) := by decide +kernel

private theorem host091_le : certificate.rowScore 22232 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host091Part00, host091Part01, host091Part02, host091Part03, host091Part04, host091Part05, host091Part06, host091Part07, host091Part08, host091Part09, host091Part10, host091Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host092Part00 : certificate.poseBlockScore 6715 poses000To060 = (733046848 : Int) := by decide +kernel

private theorem host092Part01 : certificate.poseBlockScore 6715 poses060To120 = (531860000 : Int) := by decide +kernel

private theorem host092Part02 : certificate.poseBlockScore 6715 poses120To180 = (-718555804 : Int) := by decide +kernel

private theorem host092Part03 : certificate.poseBlockScore 6715 poses180To240 = (-451807916 : Int) := by decide +kernel

private theorem host092Part04 : certificate.poseBlockScore 6715 poses240To300 = (484973956 : Int) := by decide +kernel

private theorem host092Part05 : certificate.poseBlockScore 6715 poses300To360 = (779932892 : Int) := by decide +kernel

private theorem host092Part06 : certificate.poseBlockScore 6715 poses360To420 = (232877832 : Int) := by decide +kernel

private theorem host092Part07 : certificate.poseBlockScore 6715 poses420To480 = (141102304 : Int) := by decide +kernel

private theorem host092Part08 : certificate.poseBlockScore 6715 poses480To540 = (348619842 : Int) := by decide +kernel

private theorem host092Part09 : certificate.poseBlockScore 6715 poses540To600 = (25360294 : Int) := by decide +kernel

private theorem host092Part10 : certificate.poseBlockScore 6715 poses600To660 = (-328442996 : Int) := by decide +kernel

private theorem host092Part11 : certificate.poseBlockScore 6715 poses660To720 = (-841920724 : Int) := by decide +kernel

private theorem host092_le : certificate.rowScore 6715 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host092Part00, host092Part01, host092Part02, host092Part03, host092Part04, host092Part05, host092Part06, host092Part07, host092Part08, host092Part09, host092Part10, host092Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host093Part00 : certificate.poseBlockScore 15768 poses000To060 = (364085164 : Int) := by decide +kernel

private theorem host093Part01 : certificate.poseBlockScore 15768 poses060To120 = (322880456 : Int) := by decide +kernel

private theorem host093Part02 : certificate.poseBlockScore 15768 poses120To180 = (364085164 : Int) := by decide +kernel

private theorem host093Part03 : certificate.poseBlockScore 15768 poses180To240 = (322880456 : Int) := by decide +kernel

private theorem host093Part04 : certificate.poseBlockScore 15768 poses240To300 = (364085164 : Int) := by decide +kernel

private theorem host093Part05 : certificate.poseBlockScore 15768 poses300To360 = (322880456 : Int) := by decide +kernel

private theorem host093Part06 : certificate.poseBlockScore 15768 poses360To420 = (364085164 : Int) := by decide +kernel

private theorem host093Part07 : certificate.poseBlockScore 15768 poses420To480 = (322880456 : Int) := by decide +kernel

private theorem host093Part08 : certificate.poseBlockScore 15768 poses480To540 = (-248412988 : Int) := by decide +kernel

private theorem host093Part09 : certificate.poseBlockScore 15768 poses540To600 = (260092876 : Int) := by decide +kernel

private theorem host093Part10 : certificate.poseBlockScore 15768 poses600To660 = (-248412988 : Int) := by decide +kernel

private theorem host093Part11 : certificate.poseBlockScore 15768 poses660To720 = (260092876 : Int) := by decide +kernel

private theorem host093_le : certificate.rowScore 15768 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host093Part00, host093Part01, host093Part02, host093Part03, host093Part04, host093Part05, host093Part06, host093Part07, host093Part08, host093Part09, host093Part10, host093Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host094Part00 : certificate.poseBlockScore 24113 poses000To060 = (2376705736 : Int) := by decide +kernel

private theorem host094Part01 : certificate.poseBlockScore 24113 poses060To120 = (-993934266 : Int) := by decide +kernel

private theorem host094Part02 : certificate.poseBlockScore 24113 poses120To180 = (92426228 : Int) := by decide +kernel

private theorem host094Part03 : certificate.poseBlockScore 24113 poses180To240 = (-189960792 : Int) := by decide +kernel

private theorem host094Part04 : certificate.poseBlockScore 24113 poses240To300 = (1319065394 : Int) := by decide +kernel

private theorem host094Part05 : certificate.poseBlockScore 24113 poses300To360 = (-790871810 : Int) := by decide +kernel

private theorem host094Part06 : certificate.poseBlockScore 24113 poses360To420 = (-247663888 : Int) := by decide +kernel

private theorem host094Part07 : certificate.poseBlockScore 24113 poses420To480 = (1095494888 : Int) := by decide +kernel

private theorem host094Part08 : certificate.poseBlockScore 24113 poses480To540 = (-451869792 : Int) := by decide +kernel

private theorem host094Part09 : certificate.poseBlockScore 24113 poses540To600 = (-1010770642 : Int) := by decide +kernel

private theorem host094Part10 : certificate.poseBlockScore 24113 poses600To660 = (78144988 : Int) := by decide +kernel

private theorem host094Part11 : certificate.poseBlockScore 24113 poses660To720 = (-425800366 : Int) := by decide +kernel

private theorem host094_le : certificate.rowScore 24113 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host094Part00, host094Part01, host094Part02, host094Part03, host094Part04, host094Part05, host094Part06, host094Part07, host094Part08, host094Part09, host094Part10, host094Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host095Part00 : certificate.poseBlockScore 20723 poses000To060 = (485726052 : Int) := by decide +kernel

private theorem host095Part01 : certificate.poseBlockScore 20723 poses060To120 = (-466546712 : Int) := by decide +kernel

private theorem host095Part02 : certificate.poseBlockScore 20723 poses120To180 = (-342060550 : Int) := by decide +kernel

private theorem host095Part03 : certificate.poseBlockScore 20723 poses180To240 = (1662996554 : Int) := by decide +kernel

private theorem host095Part04 : certificate.poseBlockScore 20723 poses240To300 = (-81475772 : Int) := by decide +kernel

private theorem host095Part05 : certificate.poseBlockScore 20723 poses300To360 = (-522157220 : Int) := by decide +kernel

private theorem host095Part06 : certificate.poseBlockScore 20723 poses360To420 = (-493368572 : Int) := by decide +kernel

private theorem host095Part07 : certificate.poseBlockScore 20723 poses420To480 = (-110264420 : Int) := by decide +kernel

private theorem host095Part08 : certificate.poseBlockScore 20723 poses480To540 = (200724598 : Int) := by decide +kernel

private theorem host095Part09 : certificate.poseBlockScore 20723 poses540To600 = (-181545258 : Int) := by decide +kernel

private theorem host095Part10 : certificate.poseBlockScore 20723 poses600To660 = (924984976 : Int) := by decide +kernel

private theorem host095Part11 : certificate.poseBlockScore 20723 poses660To720 = (-1746340604 : Int) := by decide +kernel

private theorem host095_le : certificate.rowScore 20723 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host095Part00, host095Part01, host095Part02, host095Part03, host095Part04, host095Part05, host095Part06, host095Part07, host095Part08, host095Part09, host095Part10, host095Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows088To096_checked : certificate.checkRows [31394, 17015, 11083, 22232, 6715, 15768, 24113, 20723] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host088_le
  · exact host089_le
  · exact host090_le
  · exact host091_le
  · exact host092_le
  · exact host093_le
  · exact host094_le
  · exact host095_le

end Jacobson.Certificate.InducedPentagon.Numeric
