import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host096Part00 : certificate.poseBlockScore 6717 poses000To060 = (-46112700 : Int) := by decide +kernel

private theorem host096Part01 : certificate.poseBlockScore 6717 poses060To120 = (153843352 : Int) := by decide +kernel

private theorem host096Part02 : certificate.poseBlockScore 6717 poses120To180 = (129960090 : Int) := by decide +kernel

private theorem host096Part03 : certificate.poseBlockScore 6717 poses180To240 = (31287196 : Int) := by decide +kernel

private theorem host096Part04 : certificate.poseBlockScore 6717 poses240To300 = (-804194466 : Int) := by decide +kernel

private theorem host096Part05 : certificate.poseBlockScore 6717 poses300To360 = (-1066980362 : Int) := by decide +kernel

private theorem host096Part06 : certificate.poseBlockScore 6717 poses360To420 = (728598636 : Int) := by decide +kernel

private theorem host096Part07 : certificate.poseBlockScore 6717 poses420To480 = (1168158588 : Int) := by decide +kernel

private theorem host096Part08 : certificate.poseBlockScore 6717 poses480To540 = (-1168989340 : Int) := by decide +kernel

private theorem host096Part09 : certificate.poseBlockScore 6717 poses540To600 = (-424769236 : Int) := by decide +kernel

private theorem host096Part10 : certificate.poseBlockScore 6717 poses600To660 = (-184463420 : Int) := by decide +kernel

private theorem host096Part11 : certificate.poseBlockScore 6717 poses660To720 = (345710706 : Int) := by decide +kernel

private theorem host096_le : certificate.rowScore 6717 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host096Part00, host096Part01, host096Part02, host096Part03, host096Part04, host096Part05, host096Part06, host096Part07, host096Part08, host096Part09, host096Part10, host096Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host097Part00 : certificate.poseBlockScore 18168 poses000To060 = (-390663560 : Int) := by decide +kernel

private theorem host097Part01 : certificate.poseBlockScore 18168 poses060To120 = (-441233816 : Int) := by decide +kernel

private theorem host097Part02 : certificate.poseBlockScore 18168 poses120To180 = (367069984 : Int) := by decide +kernel

private theorem host097Part03 : certificate.poseBlockScore 18168 poses180To240 = (-393459276 : Int) := by decide +kernel

private theorem host097Part04 : certificate.poseBlockScore 18168 poses240To300 = (367069984 : Int) := by decide +kernel

private theorem host097Part05 : certificate.poseBlockScore 18168 poses300To360 = (-393459276 : Int) := by decide +kernel

private theorem host097Part06 : certificate.poseBlockScore 18168 poses360To420 = (835964288 : Int) := by decide +kernel

private theorem host097Part07 : certificate.poseBlockScore 18168 poses420To480 = (2722248684 : Int) := by decide +kernel

private theorem host097Part08 : certificate.poseBlockScore 18168 poses480To540 = (342168612 : Int) := by decide +kernel

private theorem host097Part09 : certificate.poseBlockScore 18168 poses540To600 = (588645480 : Int) := by decide +kernel

private theorem host097Part10 : certificate.poseBlockScore 18168 poses600To660 = (-390663560 : Int) := by decide +kernel

private theorem host097Part11 : certificate.poseBlockScore 18168 poses660To720 = (-441233816 : Int) := by decide +kernel

private theorem host097_le : certificate.rowScore 18168 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host097Part00, host097Part01, host097Part02, host097Part03, host097Part04, host097Part05, host097Part06, host097Part07, host097Part08, host097Part09, host097Part10, host097Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host098Part00 : certificate.poseBlockScore 29481 poses000To060 = (-806663536 : Int) := by decide +kernel

private theorem host098Part01 : certificate.poseBlockScore 29481 poses060To120 = (-78984236 : Int) := by decide +kernel

private theorem host098Part02 : certificate.poseBlockScore 29481 poses120To180 = (-910785060 : Int) := by decide +kernel

private theorem host098Part03 : certificate.poseBlockScore 29481 poses180To240 = (1943921016 : Int) := by decide +kernel

private theorem host098Part04 : certificate.poseBlockScore 29481 poses240To300 = (-577268068 : Int) := by decide +kernel

private theorem host098Part05 : certificate.poseBlockScore 29481 poses300To360 = (-308379704 : Int) := by decide +kernel

private theorem host098Part06 : certificate.poseBlockScore 29481 poses360To420 = (643550590 : Int) := by decide +kernel

private theorem host098Part07 : certificate.poseBlockScore 29481 poses420To480 = (-579361168 : Int) := by decide +kernel

private theorem host098Part08 : certificate.poseBlockScore 29481 poses480To540 = (608407230 : Int) := by decide +kernel

private theorem host098Part09 : certificate.poseBlockScore 29481 poses540To600 = (-544217808 : Int) := by decide +kernel

private theorem host098Part10 : certificate.poseBlockScore 29481 poses600To660 = (829755836 : Int) := by decide +kernel

private theorem host098Part11 : certificate.poseBlockScore 29481 poses660To720 = (-310963732 : Int) := by decide +kernel

private theorem host098_le : certificate.rowScore 29481 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host098Part00, host098Part01, host098Part02, host098Part03, host098Part04, host098Part05, host098Part06, host098Part07, host098Part08, host098Part09, host098Part10, host098Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host099Part00 : certificate.poseBlockScore 22321 poses000To060 = (287589600 : Int) := by decide +kernel

private theorem host099Part01 : certificate.poseBlockScore 22321 poses060To120 = (287589600 : Int) := by decide +kernel

private theorem host099Part02 : certificate.poseBlockScore 22321 poses120To180 = (985126706 : Int) := by decide +kernel

private theorem host099Part03 : certificate.poseBlockScore 22321 poses180To240 = (-803901172 : Int) := by decide +kernel

private theorem host099Part04 : certificate.poseBlockScore 22321 poses240To300 = (502593034 : Int) := by decide +kernel

private theorem host099Part05 : certificate.poseBlockScore 22321 poses300To360 = (-321367500 : Int) := by decide +kernel

private theorem host099Part06 : certificate.poseBlockScore 22321 poses360To420 = (287589600 : Int) := by decide +kernel

private theorem host099Part07 : certificate.poseBlockScore 22321 poses420To480 = (287589600 : Int) := by decide +kernel

private theorem host099Part08 : certificate.poseBlockScore 22321 poses480To540 = (-321367500 : Int) := by decide +kernel

private theorem host099Part09 : certificate.poseBlockScore 22321 poses540To600 = (502593034 : Int) := by decide +kernel

private theorem host099Part10 : certificate.poseBlockScore 22321 poses600To660 = (-803901172 : Int) := by decide +kernel

private theorem host099Part11 : certificate.poseBlockScore 22321 poses660To720 = (985126706 : Int) := by decide +kernel

private theorem host099_le : certificate.rowScore 22321 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host099Part00, host099Part01, host099Part02, host099Part03, host099Part04, host099Part05, host099Part06, host099Part07, host099Part08, host099Part09, host099Part10, host099Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host100Part00 : certificate.poseBlockScore 6969 poses000To060 = (1089483396 : Int) := by decide +kernel

private theorem host100Part01 : certificate.poseBlockScore 6969 poses060To120 = (-1446467124 : Int) := by decide +kernel

private theorem host100Part02 : certificate.poseBlockScore 6969 poses120To180 = (-467776644 : Int) := by decide +kernel

private theorem host100Part03 : certificate.poseBlockScore 6969 poses180To240 = (-77516672 : Int) := by decide +kernel

private theorem host100Part04 : certificate.poseBlockScore 6969 poses240To300 = (1091650500 : Int) := by decide +kernel

private theorem host100Part05 : certificate.poseBlockScore 6969 poses300To360 = (-1448634228 : Int) := by decide +kernel

private theorem host100Part06 : certificate.poseBlockScore 6969 poses360To420 = (-937955804 : Int) := by decide +kernel

private theorem host100Part07 : certificate.poseBlockScore 6969 poses420To480 = (3226307290 : Int) := by decide +kernel

private theorem host100Part08 : certificate.poseBlockScore 6969 poses480To540 = (2402998162 : Int) := by decide +kernel

private theorem host100Part09 : certificate.poseBlockScore 6969 poses540To600 = (-114646676 : Int) := by decide +kernel

private theorem host100Part10 : certificate.poseBlockScore 6969 poses600To660 = (-491956184 : Int) := by decide +kernel

private theorem host100Part11 : certificate.poseBlockScore 6969 poses660To720 = (-53337132 : Int) := by decide +kernel

private theorem host100_le : certificate.rowScore 6969 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host100Part00, host100Part01, host100Part02, host100Part03, host100Part04, host100Part05, host100Part06, host100Part07, host100Part08, host100Part09, host100Part10, host100Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host101Part00 : certificate.poseBlockScore 23217 poses000To060 = (1417254692 : Int) := by decide +kernel

private theorem host101Part01 : certificate.poseBlockScore 23217 poses060To120 = (1417254692 : Int) := by decide +kernel

private theorem host101Part02 : certificate.poseBlockScore 23217 poses120To180 = (-372821932 : Int) := by decide +kernel

private theorem host101Part03 : certificate.poseBlockScore 23217 poses180To240 = (-351202432 : Int) := by decide +kernel

private theorem host101Part04 : certificate.poseBlockScore 23217 poses240To300 = (-61973190 : Int) := by decide +kernel

private theorem host101Part05 : certificate.poseBlockScore 23217 poses300To360 = (-662051174 : Int) := by decide +kernel

private theorem host101Part06 : certificate.poseBlockScore 23217 poses360To420 = (1417254692 : Int) := by decide +kernel

private theorem host101Part07 : certificate.poseBlockScore 23217 poses420To480 = (1417254692 : Int) := by decide +kernel

private theorem host101Part08 : certificate.poseBlockScore 23217 poses480To540 = (-662051174 : Int) := by decide +kernel

private theorem host101Part09 : certificate.poseBlockScore 23217 poses540To600 = (-61973190 : Int) := by decide +kernel

private theorem host101Part10 : certificate.poseBlockScore 23217 poses600To660 = (-351202432 : Int) := by decide +kernel

private theorem host101Part11 : certificate.poseBlockScore 23217 poses660To720 = (-372821932 : Int) := by decide +kernel

private theorem host101_le : certificate.rowScore 23217 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host101Part00, host101Part01, host101Part02, host101Part03, host101Part04, host101Part05, host101Part06, host101Part07, host101Part08, host101Part09, host101Part10, host101Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host102Part00 : certificate.poseBlockScore 5869 poses000To060 = (-222829332 : Int) := by decide +kernel

private theorem host102Part01 : certificate.poseBlockScore 5869 poses060To120 = (289894116 : Int) := by decide +kernel

private theorem host102Part02 : certificate.poseBlockScore 5869 poses120To180 = (29806524 : Int) := by decide +kernel

private theorem host102Part03 : certificate.poseBlockScore 5869 poses180To240 = (277725856 : Int) := by decide +kernel

private theorem host102Part04 : certificate.poseBlockScore 5869 poses240To300 = (-222829332 : Int) := by decide +kernel

private theorem host102Part05 : certificate.poseBlockScore 5869 poses300To360 = (289894116 : Int) := by decide +kernel

private theorem host102Part06 : certificate.poseBlockScore 5869 poses360To420 = (19910324 : Int) := by decide +kernel

private theorem host102Part07 : certificate.poseBlockScore 5869 poses420To480 = (287622056 : Int) := by decide +kernel

private theorem host102Part08 : certificate.poseBlockScore 5869 poses480To540 = (-18252258 : Int) := by decide +kernel

private theorem host102Part09 : certificate.poseBlockScore 5869 poses540To600 = (325784638 : Int) := by decide +kernel

private theorem host102Part10 : certificate.poseBlockScore 5869 poses600To660 = (857520378 : Int) := by decide +kernel

private theorem host102Part11 : certificate.poseBlockScore 5869 poses660To720 = (857520378 : Int) := by decide +kernel

private theorem host102_le : certificate.rowScore 5869 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host102Part00, host102Part01, host102Part02, host102Part03, host102Part04, host102Part05, host102Part06, host102Part07, host102Part08, host102Part09, host102Part10, host102Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host103Part00 : certificate.poseBlockScore 3943 poses000To060 = (261940028 : Int) := by decide +kernel

private theorem host103Part01 : certificate.poseBlockScore 3943 poses060To120 = (14908244 : Int) := by decide +kernel

private theorem host103Part02 : certificate.poseBlockScore 3943 poses120To180 = (-609144178 : Int) := by decide +kernel

private theorem host103Part03 : certificate.poseBlockScore 3943 poses180To240 = (-631874270 : Int) := by decide +kernel

private theorem host103Part04 : certificate.poseBlockScore 3943 poses240To300 = (2292699216 : Int) := by decide +kernel

private theorem host103Part05 : certificate.poseBlockScore 3943 poses300To360 = (1425305548 : Int) := by decide +kernel

private theorem host103Part06 : certificate.poseBlockScore 3943 poses360To420 = (261940028 : Int) := by decide +kernel

private theorem host103Part07 : certificate.poseBlockScore 3943 poses420To480 = (14908244 : Int) := by decide +kernel

private theorem host103Part08 : certificate.poseBlockScore 3943 poses480To540 = (26369820 : Int) := by decide +kernel

private theorem host103Part09 : certificate.poseBlockScore 3943 poses540To600 = (-444235796 : Int) := by decide +kernel

private theorem host103Part10 : certificate.poseBlockScore 3943 poses600To660 = (114319368 : Int) := by decide +kernel

private theorem host103Part11 : certificate.poseBlockScore 3943 poses660To720 = (45064984 : Int) := by decide +kernel

private theorem host103_le : certificate.rowScore 3943 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host103Part00, host103Part01, host103Part02, host103Part03, host103Part04, host103Part05, host103Part06, host103Part07, host103Part08, host103Part09, host103Part10, host103Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows096To104_checked : certificate.checkRows [6717, 18168, 29481, 22321, 6969, 23217, 5869, 3943] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host096_le
  · exact host097_le
  · exact host098_le
  · exact host099_le
  · exact host100_le
  · exact host101_le
  · exact host102_le
  · exact host103_le

end Jacobson.Certificate.InducedPentagon.Numeric
