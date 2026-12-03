import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host120Part00 : certificate.poseBlockScore 24117 poses000To060 = (-759219718 : Int) := by decide +kernel

private theorem host120Part01 : certificate.poseBlockScore 24117 poses060To120 = (-57967210 : Int) := by decide +kernel

private theorem host120Part02 : certificate.poseBlockScore 24117 poses120To180 = (107885306 : Int) := by decide +kernel

private theorem host120Part03 : certificate.poseBlockScore 24117 poses180To240 = (234566032 : Int) := by decide +kernel

private theorem host120Part04 : certificate.poseBlockScore 24117 poses240To300 = (5846192 : Int) := by decide +kernel

private theorem host120Part05 : certificate.poseBlockScore 24117 poses300To360 = (387360922 : Int) := by decide +kernel

private theorem host120Part06 : certificate.poseBlockScore 24117 poses360To420 = (342837696 : Int) := by decide +kernel

private theorem host120Part07 : certificate.poseBlockScore 24117 poses420To480 = (-316315958 : Int) := by decide +kernel

private theorem host120Part08 : certificate.poseBlockScore 24117 poses480To540 = (-555721720 : Int) := by decide +kernel

private theorem host120Part09 : certificate.poseBlockScore 24117 poses540To600 = (168483168 : Int) := by decide +kernel

private theorem host120Part10 : certificate.poseBlockScore 24117 poses600To660 = (399782858 : Int) := by decide +kernel

private theorem host120Part11 : certificate.poseBlockScore 24117 poses660To720 = (-373261120 : Int) := by decide +kernel

private theorem host120_le : certificate.rowScore 24117 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host120Part00, host120Part01, host120Part02, host120Part03, host120Part04, host120Part05, host120Part06, host120Part07, host120Part08, host120Part09, host120Part10, host120Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host121Part00 : certificate.poseBlockScore 23431 poses000To060 = (255099696 : Int) := by decide +kernel

private theorem host121Part01 : certificate.poseBlockScore 23431 poses060To120 = (-117856700 : Int) := by decide +kernel

private theorem host121Part02 : certificate.poseBlockScore 23431 poses120To180 = (1366346432 : Int) := by decide +kernel

private theorem host121Part03 : certificate.poseBlockScore 23431 poses180To240 = (-1229103436 : Int) := by decide +kernel

private theorem host121Part04 : certificate.poseBlockScore 23431 poses240To300 = (-838361836 : Int) := by decide +kernel

private theorem host121Part05 : certificate.poseBlockScore 23431 poses300To360 = (975604832 : Int) := by decide +kernel

private theorem host121Part06 : certificate.poseBlockScore 23431 poses360To420 = (-838361836 : Int) := by decide +kernel

private theorem host121Part07 : certificate.poseBlockScore 23431 poses420To480 = (975604832 : Int) := by decide +kernel

private theorem host121Part08 : certificate.poseBlockScore 23431 poses480To540 = (68621498 : Int) := by decide +kernel

private theorem host121Part09 : certificate.poseBlockScore 23431 poses540To600 = (68621498 : Int) := by decide +kernel

private theorem host121Part10 : certificate.poseBlockScore 23431 poses600To660 = (615352264 : Int) := by decide +kernel

private theorem host121Part11 : certificate.poseBlockScore 23431 poses660To720 = (-478109268 : Int) := by decide +kernel

private theorem host121_le : certificate.rowScore 23431 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host121Part00, host121Part01, host121Part02, host121Part03, host121Part04, host121Part05, host121Part06, host121Part07, host121Part08, host121Part09, host121Part10, host121Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host122Part00 : certificate.poseBlockScore 23221 poses000To060 = (230978214 : Int) := by decide +kernel

private theorem host122Part01 : certificate.poseBlockScore 23221 poses060To120 = (230978214 : Int) := by decide +kernel

private theorem host122Part02 : certificate.poseBlockScore 23221 poses120To180 = (449111008 : Int) := by decide +kernel

private theorem host122Part03 : certificate.poseBlockScore 23221 poses180To240 = (12845420 : Int) := by decide +kernel

private theorem host122Part04 : certificate.poseBlockScore 23221 poses240To300 = (230978214 : Int) := by decide +kernel

private theorem host122Part05 : certificate.poseBlockScore 23221 poses300To360 = (230978214 : Int) := by decide +kernel

private theorem host122Part06 : certificate.poseBlockScore 23221 poses360To420 = (230978214 : Int) := by decide +kernel

private theorem host122Part07 : certificate.poseBlockScore 23221 poses420To480 = (230978214 : Int) := by decide +kernel

private theorem host122Part08 : certificate.poseBlockScore 23221 poses480To540 = (230978214 : Int) := by decide +kernel

private theorem host122Part09 : certificate.poseBlockScore 23221 poses540To600 = (230978214 : Int) := by decide +kernel

private theorem host122Part10 : certificate.poseBlockScore 23221 poses600To660 = (12845420 : Int) := by decide +kernel

private theorem host122Part11 : certificate.poseBlockScore 23221 poses660To720 = (449111008 : Int) := by decide +kernel

private theorem host122_le : certificate.rowScore 23221 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host122Part00, host122Part01, host122Part02, host122Part03, host122Part04, host122Part05, host122Part06, host122Part07, host122Part08, host122Part09, host122Part10, host122Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host123Part00 : certificate.poseBlockScore 5871 poses000To060 = (-79493096 : Int) := by decide +kernel

private theorem host123Part01 : certificate.poseBlockScore 5871 poses060To120 = (282681920 : Int) := by decide +kernel

private theorem host123Part02 : certificate.poseBlockScore 5871 poses120To180 = (-79493096 : Int) := by decide +kernel

private theorem host123Part03 : certificate.poseBlockScore 5871 poses180To240 = (282681920 : Int) := by decide +kernel

private theorem host123Part04 : certificate.poseBlockScore 5871 poses240To300 = (-79493096 : Int) := by decide +kernel

private theorem host123Part05 : certificate.poseBlockScore 5871 poses300To360 = (282681920 : Int) := by decide +kernel

private theorem host123Part06 : certificate.poseBlockScore 5871 poses360To420 = (-79493096 : Int) := by decide +kernel

private theorem host123Part07 : certificate.poseBlockScore 5871 poses420To480 = (282681920 : Int) := by decide +kernel

private theorem host123Part08 : certificate.poseBlockScore 5871 poses480To540 = (-79493096 : Int) := by decide +kernel

private theorem host123Part09 : certificate.poseBlockScore 5871 poses540To600 = (282681920 : Int) := by decide +kernel

private theorem host123Part10 : certificate.poseBlockScore 5871 poses600To660 = (878224860 : Int) := by decide +kernel

private theorem host123Part11 : certificate.poseBlockScore 5871 poses660To720 = (878224860 : Int) := by decide +kernel

private theorem host123_le : certificate.rowScore 5871 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host123Part00, host123Part01, host123Part02, host123Part03, host123Part04, host123Part05, host123Part06, host123Part07, host123Part08, host123Part09, host123Part10, host123Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host124Part00 : certificate.poseBlockScore 22253 poses000To060 = (-232998792 : Int) := by decide +kernel

private theorem host124Part01 : certificate.poseBlockScore 22253 poses060To120 = (-92780928 : Int) := by decide +kernel

private theorem host124Part02 : certificate.poseBlockScore 22253 poses120To180 = (-46958180 : Int) := by decide +kernel

private theorem host124Part03 : certificate.poseBlockScore 22253 poses180To240 = (-99343076 : Int) := by decide +kernel

private theorem host124Part04 : certificate.poseBlockScore 22253 poses240To300 = (-232998792 : Int) := by decide +kernel

private theorem host124Part05 : certificate.poseBlockScore 22253 poses300To360 = (-92780928 : Int) := by decide +kernel

private theorem host124Part06 : certificate.poseBlockScore 22253 poses360To420 = (-44285384 : Int) := by decide +kernel

private theorem host124Part07 : certificate.poseBlockScore 22253 poses420To480 = (-102015872 : Int) := by decide +kernel

private theorem host124Part08 : certificate.poseBlockScore 22253 poses480To540 = (2536851652 : Int) := by decide +kernel

private theorem host124Part09 : certificate.poseBlockScore 22253 poses540To600 = (1678735436 : Int) := by decide +kernel

private theorem host124Part10 : certificate.poseBlockScore 22253 poses600To660 = (-506297738 : Int) := by decide +kernel

private theorem host124Part11 : certificate.poseBlockScore 22253 poses660To720 = (7091534 : Int) := by decide +kernel

private theorem host124_le : certificate.rowScore 22253 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host124Part00, host124Part01, host124Part02, host124Part03, host124Part04, host124Part05, host124Part06, host124Part07, host124Part08, host124Part09, host124Part10, host124Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host125Part00 : certificate.poseBlockScore 5885 poses000To060 = (2016399292 : Int) := by decide +kernel

private theorem host125Part01 : certificate.poseBlockScore 5885 poses060To120 = (686238176 : Int) := by decide +kernel

private theorem host125Part02 : certificate.poseBlockScore 5885 poses120To180 = (1216006924 : Int) := by decide +kernel

private theorem host125Part03 : certificate.poseBlockScore 5885 poses180To240 = (-411811308 : Int) := by decide +kernel

private theorem host125Part04 : certificate.poseBlockScore 5885 poses240To300 = (-818885682 : Int) := by decide +kernel

private theorem host125Part05 : certificate.poseBlockScore 5885 poses300To360 = (-260816706 : Int) := by decide +kernel

private theorem host125Part06 : certificate.poseBlockScore 5885 poses360To420 = (-244913392 : Int) := by decide +kernel

private theorem host125Part07 : certificate.poseBlockScore 5885 poses420To480 = (1049109008 : Int) := by decide +kernel

private theorem host125Part08 : certificate.poseBlockScore 5885 poses480To540 = (-355732574 : Int) := by decide +kernel

private theorem host125Part09 : certificate.poseBlockScore 5885 poses540To600 = (1159928190 : Int) := by decide +kernel

private theorem host125Part10 : certificate.poseBlockScore 5885 poses600To660 = (-370922988 : Int) := by decide +kernel

private theorem host125Part11 : certificate.poseBlockScore 5885 poses660To720 = (-891726588 : Int) := by decide +kernel

private theorem host125_le : certificate.rowScore 5885 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host125Part00, host125Part01, host125Part02, host125Part03, host125Part04, host125Part05, host125Part06, host125Part07, host125Part08, host125Part09, host125Part10, host125Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host126Part00 : certificate.poseBlockScore 32153 poses000To060 = (321231568 : Int) := by decide +kernel

private theorem host126Part01 : certificate.poseBlockScore 32153 poses060To120 = (374457352 : Int) := by decide +kernel

private theorem host126Part02 : certificate.poseBlockScore 32153 poses120To180 = (321231568 : Int) := by decide +kernel

private theorem host126Part03 : certificate.poseBlockScore 32153 poses180To240 = (374457352 : Int) := by decide +kernel

private theorem host126Part04 : certificate.poseBlockScore 32153 poses240To300 = (298413364 : Int) := by decide +kernel

private theorem host126Part05 : certificate.poseBlockScore 32153 poses300To360 = (364086844 : Int) := by decide +kernel

private theorem host126Part06 : certificate.poseBlockScore 32153 poses360To420 = (301809788 : Int) := by decide +kernel

private theorem host126Part07 : certificate.poseBlockScore 32153 poses420To480 = (360690420 : Int) := by decide +kernel

private theorem host126Part08 : certificate.poseBlockScore 32153 poses480To540 = (-76708702 : Int) := by decide +kernel

private theorem host126Part09 : certificate.poseBlockScore 32153 poses540To600 = (104831618 : Int) := by decide +kernel

private theorem host126Part10 : certificate.poseBlockScore 32153 poses600To660 = (-76708702 : Int) := by decide +kernel

private theorem host126Part11 : certificate.poseBlockScore 32153 poses660To720 = (104831618 : Int) := by decide +kernel

private theorem host126_le : certificate.rowScore 32153 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host126Part00, host126Part01, host126Part02, host126Part03, host126Part04, host126Part05, host126Part06, host126Part07, host126Part08, host126Part09, host126Part10, host126Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host127Part00 : certificate.poseBlockScore 29673 poses000To060 = (170619982 : Int) := by decide +kernel

private theorem host127Part01 : certificate.poseBlockScore 29673 poses060To120 = (80153782 : Int) := by decide +kernel

private theorem host127Part02 : certificate.poseBlockScore 29673 poses120To180 = (409054736 : Int) := by decide +kernel

private theorem host127Part03 : certificate.poseBlockScore 29673 poses180To240 = (64427640 : Int) := by decide +kernel

private theorem host127Part04 : certificate.poseBlockScore 29673 poses240To300 = (-100319410 : Int) := by decide +kernel

private theorem host127Part05 : certificate.poseBlockScore 29673 poses300To360 = (351093174 : Int) := by decide +kernel

private theorem host127Part06 : certificate.poseBlockScore 29673 poses360To420 = (2234606 : Int) := by decide +kernel

private theorem host127Part07 : certificate.poseBlockScore 29673 poses420To480 = (105283302 : Int) := by decide +kernel

private theorem host127Part08 : certificate.poseBlockScore 29673 poses480To540 = (492020514 : Int) := by decide +kernel

private theorem host127Part09 : certificate.poseBlockScore 29673 poses540To600 = (-384502606 : Int) := by decide +kernel

private theorem host127Part10 : certificate.poseBlockScore 29673 poses600To660 = (315170644 : Int) := by decide +kernel

private theorem host127Part11 : certificate.poseBlockScore 29673 poses660To720 = (-34937636 : Int) := by decide +kernel

private theorem host127_le : certificate.rowScore 29673 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host127Part00, host127Part01, host127Part02, host127Part03, host127Part04, host127Part05, host127Part06, host127Part07, host127Part08, host127Part09, host127Part10, host127Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows120To128_checked : certificate.checkRows [24117, 23431, 23221, 5871, 22253, 5885, 32153, 29673] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host120_le
  · exact host121_le
  · exact host122_le
  · exact host123_le
  · exact host124_le
  · exact host125_le
  · exact host126_le
  · exact host127_le

end Jacobson.Certificate.InducedPentagon.Numeric
