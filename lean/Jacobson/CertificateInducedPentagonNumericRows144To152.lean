import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host144Part00 : certificate.poseBlockScore 22007 poses000To060 = (354656064 : Int) := by decide +kernel

private theorem host144Part01 : certificate.poseBlockScore 22007 poses060To120 = (551439180 : Int) := by decide +kernel

private theorem host144Part02 : certificate.poseBlockScore 22007 poses120To180 = (370578318 : Int) := by decide +kernel

private theorem host144Part03 : certificate.poseBlockScore 22007 poses180To240 = (370578318 : Int) := by decide +kernel

private theorem host144Part04 : certificate.poseBlockScore 22007 poses240To300 = (171810754 : Int) := by decide +kernel

private theorem host144Part05 : certificate.poseBlockScore 22007 poses300To360 = (-98916978 : Int) := by decide +kernel

private theorem host144Part06 : certificate.poseBlockScore 22007 poses360To420 = (42366000 : Int) := by decide +kernel

private theorem host144Part07 : certificate.poseBlockScore 22007 poses420To480 = (30527776 : Int) := by decide +kernel

private theorem host144Part08 : certificate.poseBlockScore 22007 poses480To540 = (354656064 : Int) := by decide +kernel

private theorem host144Part09 : certificate.poseBlockScore 22007 poses540To600 = (551439180 : Int) := by decide +kernel

private theorem host144Part10 : certificate.poseBlockScore 22007 poses600To660 = (-87078596 : Int) := by decide +kernel

private theorem host144Part11 : certificate.poseBlockScore 22007 poses660To720 = (159972372 : Int) := by decide +kernel

private theorem host144_le : certificate.rowScore 22007 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host144Part00, host144Part01, host144Part02, host144Part03, host144Part04, host144Part05, host144Part06, host144Part07, host144Part08, host144Part09, host144Part10, host144Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host145Part00 : certificate.poseBlockScore 16283 poses000To060 = (770927120 : Int) := by decide +kernel

private theorem host145Part01 : certificate.poseBlockScore 16283 poses060To120 = (28482812 : Int) := by decide +kernel

private theorem host145Part02 : certificate.poseBlockScore 16283 poses120To180 = (-492299136 : Int) := by decide +kernel

private theorem host145Part03 : certificate.poseBlockScore 16283 poses180To240 = (227156424 : Int) := by decide +kernel

private theorem host145Part04 : certificate.poseBlockScore 16283 poses240To300 = (711678292 : Int) := by decide +kernel

private theorem host145Part05 : certificate.poseBlockScore 16283 poses300To360 = (87731640 : Int) := by decide +kernel

private theorem host145Part06 : certificate.poseBlockScore 16283 poses360To420 = (-353449900 : Int) := by decide +kernel

private theorem host145Part07 : certificate.poseBlockScore 16283 poses420To480 = (88307188 : Int) := by decide +kernel

private theorem host145Part08 : certificate.poseBlockScore 16283 poses480To540 = (404743468 : Int) := by decide +kernel

private theorem host145Part09 : certificate.poseBlockScore 16283 poses540To600 = (447070612 : Int) := by decide +kernel

private theorem host145Part10 : certificate.poseBlockScore 16283 poses600To660 = (404743468 : Int) := by decide +kernel

private theorem host145Part11 : certificate.poseBlockScore 16283 poses660To720 = (447070612 : Int) := by decide +kernel

private theorem host145_le : certificate.rowScore 16283 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host145Part00, host145Part01, host145Part02, host145Part03, host145Part04, host145Part05, host145Part06, host145Part07, host145Part08, host145Part09, host145Part10, host145Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host146Part00 : certificate.poseBlockScore 24501 poses000To060 = (200114666 : Int) := by decide +kernel

private theorem host146Part01 : certificate.poseBlockScore 24501 poses060To120 = (200114666 : Int) := by decide +kernel

private theorem host146Part02 : certificate.poseBlockScore 24501 poses120To180 = (357947862 : Int) := by decide +kernel

private theorem host146Part03 : certificate.poseBlockScore 24501 poses180To240 = (134946438 : Int) := by decide +kernel

private theorem host146Part04 : certificate.poseBlockScore 24501 poses240To300 = (175464918 : Int) := by decide +kernel

private theorem host146Part05 : certificate.poseBlockScore 24501 poses300To360 = (317429382 : Int) := by decide +kernel

private theorem host146Part06 : certificate.poseBlockScore 24501 poses360To420 = (200114666 : Int) := by decide +kernel

private theorem host146Part07 : certificate.poseBlockScore 24501 poses420To480 = (200114666 : Int) := by decide +kernel

private theorem host146Part08 : certificate.poseBlockScore 24501 poses480To540 = (317429382 : Int) := by decide +kernel

private theorem host146Part09 : certificate.poseBlockScore 24501 poses540To600 = (175464918 : Int) := by decide +kernel

private theorem host146Part10 : certificate.poseBlockScore 24501 poses600To660 = (134946438 : Int) := by decide +kernel

private theorem host146Part11 : certificate.poseBlockScore 24501 poses660To720 = (357947862 : Int) := by decide +kernel

private theorem host146_le : certificate.rowScore 24501 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host146Part00, host146Part01, host146Part02, host146Part03, host146Part04, host146Part05, host146Part06, host146Part07, host146Part08, host146Part09, host146Part10, host146Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host147Part00 : certificate.poseBlockScore 30447 poses000To060 = (-41183236 : Int) := by decide +kernel

private theorem host147Part01 : certificate.poseBlockScore 30447 poses060To120 = (485091700 : Int) := by decide +kernel

private theorem host147Part02 : certificate.poseBlockScore 30447 poses120To180 = (-41183236 : Int) := by decide +kernel

private theorem host147Part03 : certificate.poseBlockScore 30447 poses180To240 = (485091700 : Int) := by decide +kernel

private theorem host147Part04 : certificate.poseBlockScore 30447 poses240To300 = (-41183236 : Int) := by decide +kernel

private theorem host147Part05 : certificate.poseBlockScore 30447 poses300To360 = (485091700 : Int) := by decide +kernel

private theorem host147Part06 : certificate.poseBlockScore 30447 poses360To420 = (-130659644 : Int) := by decide +kernel

private theorem host147Part07 : certificate.poseBlockScore 30447 poses420To480 = (305876276 : Int) := by decide +kernel

private theorem host147Part08 : certificate.poseBlockScore 30447 poses480To540 = (7031272 : Int) := by decide +kernel

private theorem host147Part09 : certificate.poseBlockScore 30447 poses540To600 = (168185360 : Int) := by decide +kernel

private theorem host147Part10 : certificate.poseBlockScore 30447 poses600To660 = (615733984 : Int) := by decide +kernel

private theorem host147Part11 : certificate.poseBlockScore 30447 poses660To720 = (474155252 : Int) := by decide +kernel

private theorem host147_le : certificate.rowScore 30447 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host147Part00, host147Part01, host147Part02, host147Part03, host147Part04, host147Part05, host147Part06, host147Part07, host147Part08, host147Part09, host147Part10, host147Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host148Part00 : certificate.poseBlockScore 4095 poses000To060 = (203211904 : Int) := by decide +kernel

private theorem host148Part01 : certificate.poseBlockScore 4095 poses060To120 = (595562432 : Int) := by decide +kernel

private theorem host148Part02 : certificate.poseBlockScore 4095 poses120To180 = (203211904 : Int) := by decide +kernel

private theorem host148Part03 : certificate.poseBlockScore 4095 poses180To240 = (595562432 : Int) := by decide +kernel

private theorem host148Part04 : certificate.poseBlockScore 4095 poses240To300 = (203211904 : Int) := by decide +kernel

private theorem host148Part05 : certificate.poseBlockScore 4095 poses300To360 = (595562432 : Int) := by decide +kernel

private theorem host148Part06 : certificate.poseBlockScore 4095 poses360To420 = (324328700 : Int) := by decide +kernel

private theorem host148Part07 : certificate.poseBlockScore 4095 poses420To480 = (-199139336 : Int) := by decide +kernel

private theorem host148Part08 : certificate.poseBlockScore 4095 poses480To540 = (193295180 : Int) := by decide +kernel

private theorem host148Part09 : certificate.poseBlockScore 4095 poses540To600 = (-68105816 : Int) := by decide +kernel

private theorem host148Part10 : certificate.poseBlockScore 4095 poses600To660 = (193295180 : Int) := by decide +kernel

private theorem host148Part11 : certificate.poseBlockScore 4095 poses660To720 = (-68105816 : Int) := by decide +kernel

private theorem host148_le : certificate.rowScore 4095 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host148Part00, host148Part01, host148Part02, host148Part03, host148Part04, host148Part05, host148Part06, host148Part07, host148Part08, host148Part09, host148Part10, host148Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host149Part00 : certificate.poseBlockScore 32667 poses000To060 = (743565224 : Int) := by decide +kernel

private theorem host149Part01 : certificate.poseBlockScore 32667 poses060To120 = (76347184 : Int) := by decide +kernel

private theorem host149Part02 : certificate.poseBlockScore 32667 poses120To180 = (-466141116 : Int) := by decide +kernel

private theorem host149Part03 : certificate.poseBlockScore 32667 poses180To240 = (295253204 : Int) := by decide +kernel

private theorem host149Part04 : certificate.poseBlockScore 32667 poses240To300 = (710126908 : Int) := by decide +kernel

private theorem host149Part05 : certificate.poseBlockScore 32667 poses300To360 = (109785500 : Int) := by decide +kernel

private theorem host149Part06 : certificate.poseBlockScore 32667 poses360To420 = (-311074232 : Int) := by decide +kernel

private theorem host149Part07 : certificate.poseBlockScore 32667 poses420To480 = (140186320 : Int) := by decide +kernel

private theorem host149Part08 : certificate.poseBlockScore 32667 poses480To540 = (440599276 : Int) := by decide +kernel

private theorem host149Part09 : certificate.poseBlockScore 32667 poses540To600 = (296561172 : Int) := by decide +kernel

private theorem host149Part10 : certificate.poseBlockScore 32667 poses600To660 = (440599276 : Int) := by decide +kernel

private theorem host149Part11 : certificate.poseBlockScore 32667 poses660To720 = (296561172 : Int) := by decide +kernel

private theorem host149_le : certificate.rowScore 32667 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host149Part00, host149Part01, host149Part02, host149Part03, host149Part04, host149Part05, host149Part06, host149Part07, host149Part08, host149Part09, host149Part10, host149Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host150Part00 : certificate.poseBlockScore 22519 poses000To060 = (606164054 : Int) := by decide +kernel

private theorem host150Part01 : certificate.poseBlockScore 22519 poses060To120 = (376087742 : Int) := by decide +kernel

private theorem host150Part02 : certificate.poseBlockScore 22519 poses120To180 = (588840668 : Int) := by decide +kernel

private theorem host150Part03 : certificate.poseBlockScore 22519 poses180To240 = (234476060 : Int) := by decide +kernel

private theorem host150Part04 : certificate.poseBlockScore 22519 poses240To300 = (165804420 : Int) := by decide +kernel

private theorem host150Part05 : certificate.poseBlockScore 22519 poses300To360 = (-140471136 : Int) := by decide +kernel

private theorem host150Part06 : certificate.poseBlockScore 22519 poses360To420 = (75806876 : Int) := by decide +kernel

private theorem host150Part07 : certificate.poseBlockScore 22519 poses420To480 = (-50473592 : Int) := by decide +kernel

private theorem host150Part08 : certificate.poseBlockScore 22519 poses480To540 = (606164054 : Int) := by decide +kernel

private theorem host150Part09 : certificate.poseBlockScore 22519 poses540To600 = (376087742 : Int) := by decide +kernel

private theorem host150Part10 : certificate.poseBlockScore 22519 poses600To660 = (-177181544 : Int) := by decide +kernel

private theorem host150Part11 : certificate.poseBlockScore 22519 poses660To720 = (111052816 : Int) := by decide +kernel

private theorem host150_le : certificate.rowScore 22519 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host150Part00, host150Part01, host150Part02, host150Part03, host150Part04, host150Part05, host150Part06, host150Part07, host150Part08, host150Part09, host150Part10, host150Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host151Part00 : certificate.poseBlockScore 30587 poses000To060 = (231031096 : Int) := by decide +kernel

private theorem host151Part01 : certificate.poseBlockScore 30587 poses060To120 = (231031096 : Int) := by decide +kernel

private theorem host151Part02 : certificate.poseBlockScore 30587 poses120To180 = (143004850 : Int) := by decide +kernel

private theorem host151Part03 : certificate.poseBlockScore 30587 poses180To240 = (319057342 : Int) := by decide +kernel

private theorem host151Part04 : certificate.poseBlockScore 30587 poses240To300 = (143004850 : Int) := by decide +kernel

private theorem host151Part05 : certificate.poseBlockScore 30587 poses300To360 = (319057342 : Int) := by decide +kernel

private theorem host151Part06 : certificate.poseBlockScore 30587 poses360To420 = (231031096 : Int) := by decide +kernel

private theorem host151Part07 : certificate.poseBlockScore 30587 poses420To480 = (231031096 : Int) := by decide +kernel

private theorem host151Part08 : certificate.poseBlockScore 30587 poses480To540 = (319057342 : Int) := by decide +kernel

private theorem host151Part09 : certificate.poseBlockScore 30587 poses540To600 = (143004850 : Int) := by decide +kernel

private theorem host151Part10 : certificate.poseBlockScore 30587 poses600To660 = (319057342 : Int) := by decide +kernel

private theorem host151Part11 : certificate.poseBlockScore 30587 poses660To720 = (143004850 : Int) := by decide +kernel

private theorem host151_le : certificate.rowScore 30587 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host151Part00, host151Part01, host151Part02, host151Part03, host151Part04, host151Part05, host151Part06, host151Part07, host151Part08, host151Part09, host151Part10, host151Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows144To152_checked : certificate.checkRows [22007, 16283, 24501, 30447, 4095, 32667, 22519, 30587] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host144_le
  · exact host145_le
  · exact host146_le
  · exact host147_le
  · exact host148_le
  · exact host149_le
  · exact host150_le
  · exact host151_le

end Jacobson.Certificate.InducedPentagon.Numeric
