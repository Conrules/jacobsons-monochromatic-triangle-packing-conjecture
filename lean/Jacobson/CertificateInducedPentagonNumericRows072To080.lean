import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host072Part00 : certificate.poseBlockScore 26850 poses000To060 = (2599904370 : Int) := by decide +kernel

private theorem host072Part01 : certificate.poseBlockScore 26850 poses060To120 = (-203075954 : Int) := by decide +kernel

private theorem host072Part02 : certificate.poseBlockScore 26850 poses120To180 = (-915631162 : Int) := by decide +kernel

private theorem host072Part03 : certificate.poseBlockScore 26850 poses180To240 = (-547803526 : Int) := by decide +kernel

private theorem host072Part04 : certificate.poseBlockScore 26850 poses240To300 = (2882073974 : Int) := by decide +kernel

private theorem host072Part05 : certificate.poseBlockScore 26850 poses300To360 = (187280906 : Int) := by decide +kernel

private theorem host072Part06 : certificate.poseBlockScore 26850 poses360To420 = (192113490 : Int) := by decide +kernel

private theorem host072Part07 : certificate.poseBlockScore 26850 poses420To480 = (-75545214 : Int) := by decide +kernel

private theorem host072Part08 : certificate.poseBlockScore 26850 poses480To540 = (187142330 : Int) := by decide +kernel

private theorem host072Part09 : certificate.poseBlockScore 26850 poses540To600 = (-70574054 : Int) := by decide +kernel

private theorem host072Part10 : certificate.poseBlockScore 26850 poses600To660 = (-750545286 : Int) := by decide +kernel

private theorem host072Part11 : certificate.poseBlockScore 26850 poses660To720 = (-712889402 : Int) := by decide +kernel

private theorem host072_le : certificate.rowScore 26850 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host072Part00, host072Part01, host072Part02, host072Part03, host072Part04, host072Part05, host072Part06, host072Part07, host072Part08, host072Part09, host072Part10, host072Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host073Part00 : certificate.poseBlockScore 13010 poses000To060 = (1721213078 : Int) := by decide +kernel

private theorem host073Part01 : certificate.poseBlockScore 13010 poses060To120 = (1721213078 : Int) := by decide +kernel

private theorem host073Part02 : certificate.poseBlockScore 13010 poses120To180 = (-402999394 : Int) := by decide +kernel

private theorem host073Part03 : certificate.poseBlockScore 13010 poses180To240 = (-429289954 : Int) := by decide +kernel

private theorem host073Part04 : certificate.poseBlockScore 13010 poses240To300 = (-82951074 : Int) := by decide +kernel

private theorem host073Part05 : certificate.poseBlockScore 13010 poses300To360 = (-82341334 : Int) := by decide +kernel

private theorem host073Part06 : certificate.poseBlockScore 13010 poses360To420 = (662118306 : Int) := by decide +kernel

private theorem host073Part07 : certificate.poseBlockScore 13010 poses420To480 = (662118306 : Int) := by decide +kernel

private theorem host073Part08 : certificate.poseBlockScore 13010 poses480To540 = (-429289954 : Int) := by decide +kernel

private theorem host073Part09 : certificate.poseBlockScore 13010 poses540To600 = (-402999394 : Int) := by decide +kernel

private theorem host073Part10 : certificate.poseBlockScore 13010 poses600To660 = (-82341334 : Int) := by decide +kernel

private theorem host073Part11 : certificate.poseBlockScore 13010 poses660To720 = (-82951074 : Int) := by decide +kernel

private theorem host073_le : certificate.rowScore 13010 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host073Part00, host073Part01, host073Part02, host073Part03, host073Part04, host073Part05, host073Part06, host073Part07, host073Part08, host073Part09, host073Part10, host073Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host074Part00 : certificate.poseBlockScore 21106 poses000To060 = (-1172469694 : Int) := by decide +kernel

private theorem host074Part01 : certificate.poseBlockScore 21106 poses060To120 = (634806616 : Int) := by decide +kernel

private theorem host074Part02 : certificate.poseBlockScore 21106 poses120To180 = (-1974768 : Int) := by decide +kernel

private theorem host074Part03 : certificate.poseBlockScore 21106 poses180To240 = (843363628 : Int) := by decide +kernel

private theorem host074Part04 : certificate.poseBlockScore 21106 poses240To300 = (-496491238 : Int) := by decide +kernel

private theorem host074Part05 : certificate.poseBlockScore 21106 poses300To360 = (-112223898 : Int) := by decide +kernel

private theorem host074Part06 : certificate.poseBlockScore 21106 poses360To420 = (151724024 : Int) := by decide +kernel

private theorem host074Part07 : certificate.poseBlockScore 21106 poses420To480 = (-760439160 : Int) := by decide +kernel

private theorem host074Part08 : certificate.poseBlockScore 21106 poses480To540 = (-943074226 : Int) := by decide +kernel

private theorem host074Part09 : certificate.poseBlockScore 21106 poses540To600 = (405411148 : Int) := by decide +kernel

private theorem host074Part10 : certificate.poseBlockScore 21106 poses600To660 = (561364272 : Int) := by decide +kernel

private theorem host074Part11 : certificate.poseBlockScore 21106 poses660To720 = (799062948 : Int) := by decide +kernel

private theorem host074_le : certificate.rowScore 21106 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host074Part00, host074Part01, host074Part02, host074Part03, host074Part04, host074Part05, host074Part06, host074Part07, host074Part08, host074Part09, host074Part10, host074Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host075Part00 : certificate.poseBlockScore 21045 poses000To060 = (69096208 : Int) := by decide +kernel

private theorem host075Part01 : certificate.poseBlockScore 21045 poses060To120 = (69096208 : Int) := by decide +kernel

private theorem host075Part02 : certificate.poseBlockScore 21045 poses120To180 = (-152664044 : Int) := by decide +kernel

private theorem host075Part03 : certificate.poseBlockScore 21045 poses180To240 = (552401160 : Int) := by decide +kernel

private theorem host075Part04 : certificate.poseBlockScore 21045 poses240To300 = (169625982 : Int) := by decide +kernel

private theorem host075Part05 : certificate.poseBlockScore 21045 poses300To360 = (230111134 : Int) := by decide +kernel

private theorem host075Part06 : certificate.poseBlockScore 21045 poses360To420 = (69096208 : Int) := by decide +kernel

private theorem host075Part07 : certificate.poseBlockScore 21045 poses420To480 = (69096208 : Int) := by decide +kernel

private theorem host075Part08 : certificate.poseBlockScore 21045 poses480To540 = (230111134 : Int) := by decide +kernel

private theorem host075Part09 : certificate.poseBlockScore 21045 poses540To600 = (169625982 : Int) := by decide +kernel

private theorem host075Part10 : certificate.poseBlockScore 21045 poses600To660 = (552401160 : Int) := by decide +kernel

private theorem host075Part11 : certificate.poseBlockScore 21045 poses660To720 = (-152664044 : Int) := by decide +kernel

private theorem host075_le : certificate.rowScore 21045 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host075Part00, host075Part01, host075Part02, host075Part03, host075Part04, host075Part05, host075Part06, host075Part07, host075Part08, host075Part09, host075Part10, host075Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host076Part00 : certificate.poseBlockScore 12857 poses000To060 = (-401977128 : Int) := by decide +kernel

private theorem host076Part01 : certificate.poseBlockScore 12857 poses060To120 = (-244861972 : Int) := by decide +kernel

private theorem host076Part02 : certificate.poseBlockScore 12857 poses120To180 = (2131190590 : Int) := by decide +kernel

private theorem host076Part03 : certificate.poseBlockScore 12857 poses180To240 = (-4285028 : Int) := by decide +kernel

private theorem host076Part04 : certificate.poseBlockScore 12857 poses240To300 = (2975108758 : Int) := by decide +kernel

private theorem host076Part05 : certificate.poseBlockScore 12857 poses300To360 = (-848203196 : Int) := by decide +kernel

private theorem host076Part06 : certificate.poseBlockScore 12857 poses360To420 = (-401977128 : Int) := by decide +kernel

private theorem host076Part07 : certificate.poseBlockScore 12857 poses420To480 = (-244861972 : Int) := by decide +kernel

private theorem host076Part08 : certificate.poseBlockScore 12857 poses480To540 = (95998092 : Int) := by decide +kernel

private theorem host076Part09 : certificate.poseBlockScore 12857 poses540To600 = (-189994688 : Int) := by decide +kernel

private theorem host076Part10 : certificate.poseBlockScore 12857 poses600To660 = (95998092 : Int) := by decide +kernel

private theorem host076Part11 : certificate.poseBlockScore 12857 poses660To720 = (-189994688 : Int) := by decide +kernel

private theorem host076_le : certificate.rowScore 12857 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host076Part00, host076Part01, host076Part02, host076Part03, host076Part04, host076Part05, host076Part06, host076Part07, host076Part08, host076Part09, host076Part10, host076Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host077Part00 : certificate.poseBlockScore 28711 poses000To060 = (2256125948 : Int) := by decide +kernel

private theorem host077Part01 : certificate.poseBlockScore 28711 poses060To120 = (-1223232852 : Int) := by decide +kernel

private theorem host077Part02 : certificate.poseBlockScore 28711 poses120To180 = (134844392 : Int) := by decide +kernel

private theorem host077Part03 : certificate.poseBlockScore 28711 poses180To240 = (41939388 : Int) := by decide +kernel

private theorem host077Part04 : certificate.poseBlockScore 28711 poses240To300 = (134844392 : Int) := by decide +kernel

private theorem host077Part05 : certificate.poseBlockScore 28711 poses300To360 = (41939388 : Int) := by decide +kernel

private theorem host077Part06 : certificate.poseBlockScore 28711 poses360To420 = (-1223232852 : Int) := by decide +kernel

private theorem host077Part07 : certificate.poseBlockScore 28711 poses420To480 = (2256125948 : Int) := by decide +kernel

private theorem host077Part08 : certificate.poseBlockScore 28711 poses480To540 = (359374536 : Int) := by decide +kernel

private theorem host077Part09 : certificate.poseBlockScore 28711 poses540To600 = (-182590756 : Int) := by decide +kernel

private theorem host077Part10 : certificate.poseBlockScore 28711 poses600To660 = (359374536 : Int) := by decide +kernel

private theorem host077Part11 : certificate.poseBlockScore 28711 poses660To720 = (-182590756 : Int) := by decide +kernel

private theorem host077_le : certificate.rowScore 28711 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host077Part00, host077Part01, host077Part02, host077Part03, host077Part04, host077Part05, host077Part06, host077Part07, host077Part08, host077Part09, host077Part10, host077Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host078Part00 : certificate.poseBlockScore 2919 poses000To060 = (-7372272 : Int) := by decide +kernel

private theorem host078Part01 : certificate.poseBlockScore 2919 poses060To120 = (510050944 : Int) := by decide +kernel

private theorem host078Part02 : certificate.poseBlockScore 2919 poses120To180 = (-553857816 : Int) := by decide +kernel

private theorem host078Part03 : certificate.poseBlockScore 2919 poses180To240 = (520927716 : Int) := by decide +kernel

private theorem host078Part04 : certificate.poseBlockScore 2919 poses240To300 = (-553857816 : Int) := by decide +kernel

private theorem host078Part05 : certificate.poseBlockScore 2919 poses300To360 = (520927716 : Int) := by decide +kernel

private theorem host078Part06 : certificate.poseBlockScore 2919 poses360To420 = (-7372272 : Int) := by decide +kernel

private theorem host078Part07 : certificate.poseBlockScore 2919 poses420To480 = (510050944 : Int) := by decide +kernel

private theorem host078Part08 : certificate.poseBlockScore 2919 poses480To540 = (795696796 : Int) := by decide +kernel

private theorem host078Part09 : certificate.poseBlockScore 2919 poses540To600 = (719424484 : Int) := by decide +kernel

private theorem host078Part10 : certificate.poseBlockScore 2919 poses600To660 = (-207224952 : Int) := by decide +kernel

private theorem host078Part11 : certificate.poseBlockScore 2919 poses660To720 = (524646532 : Int) := by decide +kernel

private theorem host078_le : certificate.rowScore 2919 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host078Part00, host078Part01, host078Part02, host078Part03, host078Part04, host078Part05, host078Part06, host078Part07, host078Part08, host078Part09, host078Part10, host078Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host079Part00 : certificate.poseBlockScore 5805 poses000To060 = (-145280608 : Int) := by decide +kernel

private theorem host079Part01 : certificate.poseBlockScore 5805 poses060To120 = (303740792 : Int) := by decide +kernel

private theorem host079Part02 : certificate.poseBlockScore 5805 poses120To180 = (-60094888 : Int) := by decide +kernel

private theorem host079Part03 : certificate.poseBlockScore 5805 poses180To240 = (218555072 : Int) := by decide +kernel

private theorem host079Part04 : certificate.poseBlockScore 5805 poses240To300 = (-145280608 : Int) := by decide +kernel

private theorem host079Part05 : certificate.poseBlockScore 5805 poses300To360 = (303740792 : Int) := by decide +kernel

private theorem host079Part06 : certificate.poseBlockScore 5805 poses360To420 = (-145280608 : Int) := by decide +kernel

private theorem host079Part07 : certificate.poseBlockScore 5805 poses420To480 = (303740792 : Int) := by decide +kernel

private theorem host079Part08 : certificate.poseBlockScore 5805 poses480To540 = (102769434 : Int) := by decide +kernel

private theorem host079Part09 : certificate.poseBlockScore 5805 poses540To600 = (353289566 : Int) := by decide +kernel

private theorem host079Part10 : certificate.poseBlockScore 5805 poses600To660 = (841231844 : Int) := by decide +kernel

private theorem host079Part11 : certificate.poseBlockScore 5805 poses660To720 = (840649284 : Int) := by decide +kernel

private theorem host079_le : certificate.rowScore 5805 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host079Part00, host079Part01, host079Part02, host079Part03, host079Part04, host079Part05, host079Part06, host079Part07, host079Part08, host079Part09, host079Part10, host079Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows072To080_checked : certificate.checkRows [26850, 13010, 21106, 21045, 12857, 28711, 2919, 5805] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host072_le
  · exact host073_le
  · exact host074_le
  · exact host075_le
  · exact host076_le
  · exact host077_le
  · exact host078_le
  · exact host079_le

end Jacobson.Certificate.InducedPentagon.Numeric
