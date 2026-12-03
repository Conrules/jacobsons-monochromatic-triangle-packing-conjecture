import Jacobson.CertificateInducedPentagonData
import Jacobson.CertificateInducedPentagonFast

namespace Jacobson.Certificate.InducedPentagon

open Flags

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host040Part00 : certificate.poseBlockScore 13452 poses000To060 = (-186589204 : Int) := by decide +kernel

private theorem host040Part01 : certificate.poseBlockScore 13452 poses060To120 = (-264809024 : Int) := by decide +kernel

private theorem host040Part02 : certificate.poseBlockScore 13452 poses120To180 = (-361370692 : Int) := by decide +kernel

private theorem host040Part03 : certificate.poseBlockScore 13452 poses180To240 = (-231487168 : Int) := by decide +kernel

private theorem host040Part04 : certificate.poseBlockScore 13452 poses240To300 = (-361370692 : Int) := by decide +kernel

private theorem host040Part05 : certificate.poseBlockScore 13452 poses300To360 = (-231487168 : Int) := by decide +kernel

private theorem host040Part06 : certificate.poseBlockScore 13452 poses360To420 = (-402201140 : Int) := by decide +kernel

private theorem host040Part07 : certificate.poseBlockScore 13452 poses420To480 = (1178585132 : Int) := by decide +kernel

private theorem host040Part08 : certificate.poseBlockScore 13452 poses480To540 = (-635098884 : Int) := by decide +kernel

private theorem host040Part09 : certificate.poseBlockScore 13452 poses540To600 = (-33105812 : Int) := by decide +kernel

private theorem host040Part10 : certificate.poseBlockScore 13452 poses600To660 = (547852572 : Int) := by decide +kernel

private theorem host040Part11 : certificate.poseBlockScore 13452 poses660To720 = (-335929260 : Int) := by decide +kernel

private theorem host040_le : certificate.rowScore 13452 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host040Part00, host040Part01, host040Part02, host040Part03, host040Part04, host040Part05, host040Part06, host040Part07, host040Part08, host040Part09, host040Part10, host040Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host041Part00 : certificate.poseBlockScore 29448 poses000To060 = (201794756 : Int) := by decide +kernel

private theorem host041Part01 : certificate.poseBlockScore 29448 poses060To120 = (1041087440 : Int) := by decide +kernel

private theorem host041Part02 : certificate.poseBlockScore 29448 poses120To180 = (201794756 : Int) := by decide +kernel

private theorem host041Part03 : certificate.poseBlockScore 29448 poses180To240 = (1041087440 : Int) := by decide +kernel

private theorem host041Part04 : certificate.poseBlockScore 29448 poses240To300 = (1022297628 : Int) := by decide +kernel

private theorem host041Part05 : certificate.poseBlockScore 29448 poses300To360 = (220584568 : Int) := by decide +kernel

private theorem host041Part06 : certificate.poseBlockScore 29448 poses360To420 = (539232884 : Int) := by decide +kernel

private theorem host041Part07 : certificate.poseBlockScore 29448 poses420To480 = (-1126214184 : Int) := by decide +kernel

private theorem host041Part08 : certificate.poseBlockScore 29448 poses480To540 = (-582759524 : Int) := by decide +kernel

private theorem host041Part09 : certificate.poseBlockScore 29448 poses540To600 = (-4221776 : Int) := by decide +kernel

private theorem host041Part10 : certificate.poseBlockScore 29448 poses600To660 = (366303610 : Int) := by decide +kernel

private theorem host041Part11 : certificate.poseBlockScore 29448 poses660To720 = (-953284910 : Int) := by decide +kernel

private theorem host041_le : certificate.rowScore 29448 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host041Part00, host041Part01, host041Part02, host041Part03, host041Part04, host041Part05, host041Part06, host041Part07, host041Part08, host041Part09, host041Part10, host041Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host042Part00 : certificate.poseBlockScore 5304 poses000To060 = (-387960844 : Int) := by decide +kernel

private theorem host042Part01 : certificate.poseBlockScore 5304 poses060To120 = (3653657888 : Int) := by decide +kernel

private theorem host042Part02 : certificate.poseBlockScore 5304 poses120To180 = (-388764536 : Int) := by decide +kernel

private theorem host042Part03 : certificate.poseBlockScore 5304 poses180To240 = (-248975176 : Int) := by decide +kernel

private theorem host042Part04 : certificate.poseBlockScore 5304 poses240To300 = (-388764536 : Int) := by decide +kernel

private theorem host042Part05 : certificate.poseBlockScore 5304 poses300To360 = (-248975176 : Int) := by decide +kernel

private theorem host042Part06 : certificate.poseBlockScore 5304 poses360To420 = (-271059104 : Int) := by decide +kernel

private theorem host042Part07 : certificate.poseBlockScore 5304 poses420To480 = (-212755736 : Int) := by decide +kernel

private theorem host042Part08 : certificate.poseBlockScore 5304 poses480To540 = (-1662697028 : Int) := by decide +kernel

private theorem host042Part09 : certificate.poseBlockScore 5304 poses540To600 = (3515545236 : Int) := by decide +kernel

private theorem host042Part10 : certificate.poseBlockScore 5304 poses600To660 = (265550612 : Int) := by decide +kernel

private theorem host042Part11 : certificate.poseBlockScore 5304 poses660To720 = (-852338824 : Int) := by decide +kernel

private theorem host042_le : certificate.rowScore 5304 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host042Part00, host042Part01, host042Part02, host042Part03, host042Part04, host042Part05, host042Part06, host042Part07, host042Part08, host042Part09, host042Part10, host042Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host043Part00 : certificate.poseBlockScore 126 poses000To060 = (2071319752 : Int) := by decide +kernel

private theorem host043Part01 : certificate.poseBlockScore 126 poses060To120 = (-503453964 : Int) := by decide +kernel

private theorem host043Part02 : certificate.poseBlockScore 126 poses120To180 = (3249439820 : Int) := by decide +kernel

private theorem host043Part03 : certificate.poseBlockScore 126 poses180To240 = (258044008 : Int) := by decide +kernel

private theorem host043Part04 : certificate.poseBlockScore 126 poses240To300 = (154492680 : Int) := by decide +kernel

private theorem host043Part05 : certificate.poseBlockScore 126 poses300To360 = (-408830932 : Int) := by decide +kernel

private theorem host043Part06 : certificate.poseBlockScore 126 poses360To420 = (648129740 : Int) := by decide +kernel

private theorem host043Part07 : certificate.poseBlockScore 126 poses420To480 = (-902467992 : Int) := by decide +kernel

private theorem host043Part08 : certificate.poseBlockScore 126 poses480To540 = (-287892756 : Int) := by decide +kernel

private theorem host043Part09 : certificate.poseBlockScore 126 poses540To600 = (-609039284 : Int) := by decide +kernel

private theorem host043Part10 : certificate.poseBlockScore 126 poses600To660 = (-287892756 : Int) := by decide +kernel

private theorem host043Part11 : certificate.poseBlockScore 126 poses660To720 = (-609039284 : Int) := by decide +kernel

private theorem host043_le : certificate.rowScore 126 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host043Part00, host043Part01, host043Part02, host043Part03, host043Part04, host043Part05, host043Part06, host043Part07, host043Part08, host043Part09, host043Part10, host043Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host044Part00 : certificate.poseBlockScore 9442 poses000To060 = (123402104 : Int) := by decide +kernel

private theorem host044Part01 : certificate.poseBlockScore 9442 poses060To120 = (88839794 : Int) := by decide +kernel

private theorem host044Part02 : certificate.poseBlockScore 9442 poses120To180 = (-947484958 : Int) := by decide +kernel

private theorem host044Part03 : certificate.poseBlockScore 9442 poses180To240 = (718297040 : Int) := by decide +kernel

private theorem host044Part04 : certificate.poseBlockScore 9442 poses240To300 = (-178822788 : Int) := by decide +kernel

private theorem host044Part05 : certificate.poseBlockScore 9442 poses300To360 = (-34785548 : Int) := by decide +kernel

private theorem host044Part06 : certificate.poseBlockScore 9442 poses360To420 = (-63455390 : Int) := by decide +kernel

private theorem host044Part07 : certificate.poseBlockScore 9442 poses420To480 = (-631690062 : Int) := by decide +kernel

private theorem host044Part08 : certificate.poseBlockScore 9442 poses480To540 = (217377996 : Int) := by decide +kernel

private theorem host044Part09 : certificate.poseBlockScore 9442 poses540To600 = (-195722980 : Int) := by decide +kernel

private theorem host044Part10 : certificate.poseBlockScore 9442 poses600To660 = (-421723664 : Int) := by decide +kernel

private theorem host044Part11 : certificate.poseBlockScore 9442 poses660To720 = (70519866 : Int) := by decide +kernel

private theorem host044_le : certificate.rowScore 9442 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host044Part00, host044Part01, host044Part02, host044Part03, host044Part04, host044Part05, host044Part06, host044Part07, host044Part08, host044Part09, host044Part10, host044Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host045Part00 : certificate.poseBlockScore 8302 poses000To060 = (-422504360 : Int) := by decide +kernel

private theorem host045Part01 : certificate.poseBlockScore 8302 poses060To120 = (973257744 : Int) := by decide +kernel

private theorem host045Part02 : certificate.poseBlockScore 8302 poses120To180 = (358440194 : Int) := by decide +kernel

private theorem host045Part03 : certificate.poseBlockScore 8302 poses180To240 = (-855812498 : Int) := by decide +kernel

private theorem host045Part04 : certificate.poseBlockScore 8302 poses240To300 = (-533858216 : Int) := by decide +kernel

private theorem host045Part05 : certificate.poseBlockScore 8302 poses300To360 = (36485912 : Int) := by decide +kernel

private theorem host045Part06 : certificate.poseBlockScore 8302 poses360To420 = (-422504360 : Int) := by decide +kernel

private theorem host045Part07 : certificate.poseBlockScore 8302 poses420To480 = (973257744 : Int) := by decide +kernel

private theorem host045Part08 : certificate.poseBlockScore 8302 poses480To540 = (-310940068 : Int) := by decide +kernel

private theorem host045Part09 : certificate.poseBlockScore 8302 poses540To600 = (1488653284 : Int) := by decide +kernel

private theorem host045Part10 : certificate.poseBlockScore 8302 poses600To660 = (610805024 : Int) := by decide +kernel

private theorem host045Part11 : certificate.poseBlockScore 8302 poses660To720 = (566908192 : Int) := by decide +kernel

private theorem host045_le : certificate.rowScore 8302 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host045Part00, host045Part01, host045Part02, host045Part03, host045Part04, host045Part05, host045Part06, host045Part07, host045Part08, host045Part09, host045Part10, host045Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host046Part00 : certificate.poseBlockScore 15426 poses000To060 = (936832868 : Int) := by decide +kernel

private theorem host046Part01 : certificate.poseBlockScore 15426 poses060To120 = (-446505220 : Int) := by decide +kernel

private theorem host046Part02 : certificate.poseBlockScore 15426 poses120To180 = (833561828 : Int) := by decide +kernel

private theorem host046Part03 : certificate.poseBlockScore 15426 poses180To240 = (-343234180 : Int) := by decide +kernel

private theorem host046Part04 : certificate.poseBlockScore 15426 poses240To300 = (1223945616 : Int) := by decide +kernel

private theorem host046Part05 : certificate.poseBlockScore 15426 poses300To360 = (-537410588 : Int) := by decide +kernel

private theorem host046Part06 : certificate.poseBlockScore 15426 poses360To420 = (1133844600 : Int) := by decide +kernel

private theorem host046Part07 : certificate.poseBlockScore 15426 poses420To480 = (-447309572 : Int) := by decide +kernel

private theorem host046Part08 : certificate.poseBlockScore 15426 poses480To540 = (-601933158 : Int) := by decide +kernel

private theorem host046Part09 : certificate.poseBlockScore 15426 poses540To600 = (-473010514 : Int) := by decide +kernel

private theorem host046Part10 : certificate.poseBlockScore 15426 poses600To660 = (-601933158 : Int) := by decide +kernel

private theorem host046Part11 : certificate.poseBlockScore 15426 poses660To720 = (-473010514 : Int) := by decide +kernel

private theorem host046_le : certificate.rowScore 15426 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host046Part00, host046Part01, host046Part02, host046Part03, host046Part04, host046Part05, host046Part06, host046Part07, host046Part08, host046Part09, host046Part10, host046Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host047Part00 : certificate.poseBlockScore 28679 poses000To060 = (2283254000 : Int) := by decide +kernel

private theorem host047Part01 : certificate.poseBlockScore 28679 poses060To120 = (-1177904616 : Int) := by decide +kernel

private theorem host047Part02 : certificate.poseBlockScore 28679 poses120To180 = (136664264 : Int) := by decide +kernel

private theorem host047Part03 : certificate.poseBlockScore 28679 poses180To240 = (55647876 : Int) := by decide +kernel

private theorem host047Part04 : certificate.poseBlockScore 28679 poses240To300 = (136664264 : Int) := by decide +kernel

private theorem host047Part05 : certificate.poseBlockScore 28679 poses300To360 = (55647876 : Int) := by decide +kernel

private theorem host047Part06 : certificate.poseBlockScore 28679 poses360To420 = (-1416017072 : Int) := by decide +kernel

private theorem host047Part07 : certificate.poseBlockScore 28679 poses420To480 = (2209374980 : Int) := by decide +kernel

private theorem host047Part08 : certificate.poseBlockScore 28679 poses480To540 = (412650664 : Int) := by decide +kernel

private theorem host047Part09 : certificate.poseBlockScore 28679 poses540To600 = (-167745316 : Int) := by decide +kernel

private theorem host047Part10 : certificate.poseBlockScore 28679 poses600To660 = (412650664 : Int) := by decide +kernel

private theorem host047Part11 : certificate.poseBlockScore 28679 poses660To720 = (-167745316 : Int) := by decide +kernel

private theorem host047_le : certificate.rowScore 28679 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host047Part00, host047Part01, host047Part02, host047Part03, host047Part04, host047Part05, host047Part06, host047Part07, host047Part08, host047Part09, host047Part10, host047Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows040To048_checked : certificate.checkRows [13452, 29448, 5304, 126, 9442, 8302, 15426, 28679] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host040_le
  · exact host041_le
  · exact host042_le
  · exact host043_le
  · exact host044_le
  · exact host045_le
  · exact host046_le
  · exact host047_le

end Jacobson.Certificate.InducedPentagon
