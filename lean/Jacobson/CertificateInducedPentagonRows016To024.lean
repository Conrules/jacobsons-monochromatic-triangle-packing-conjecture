import Jacobson.CertificateInducedPentagonData
import Jacobson.CertificateInducedPentagonFast

namespace Jacobson.Certificate.InducedPentagon

open Flags

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host016Part00 : certificate.poseBlockScore 20528 poses000To060 = (232104556 : Int) := by decide +kernel

private theorem host016Part01 : certificate.poseBlockScore 20528 poses060To120 = (-438772540 : Int) := by decide +kernel

private theorem host016Part02 : certificate.poseBlockScore 20528 poses120To180 = (397958690 : Int) := by decide +kernel

private theorem host016Part03 : certificate.poseBlockScore 20528 poses180To240 = (281435398 : Int) := by decide +kernel

private theorem host016Part04 : certificate.poseBlockScore 20528 poses240To300 = (397958690 : Int) := by decide +kernel

private theorem host016Part05 : certificate.poseBlockScore 20528 poses300To360 = (281435398 : Int) := by decide +kernel

private theorem host016Part06 : certificate.poseBlockScore 20528 poses360To420 = (232104556 : Int) := by decide +kernel

private theorem host016Part07 : certificate.poseBlockScore 20528 poses420To480 = (-438772540 : Int) := by decide +kernel

private theorem host016Part08 : certificate.poseBlockScore 20528 poses480To540 = (85999136 : Int) := by decide +kernel

private theorem host016Part09 : certificate.poseBlockScore 20528 poses540To600 = (827356652 : Int) := by decide +kernel

private theorem host016Part10 : certificate.poseBlockScore 20528 poses600To660 = (141432800 : Int) := by decide +kernel

private theorem host016Part11 : certificate.poseBlockScore 20528 poses660To720 = (771922988 : Int) := by decide +kernel

private theorem host016_le : certificate.rowScore 20528 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host016Part00, host016Part01, host016Part02, host016Part03, host016Part04, host016Part05, host016Part06, host016Part07, host016Part08, host016Part09, host016Part10, host016Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host017Part00 : certificate.poseBlockScore 8266 poses000To060 = (593482782 : Int) := by decide +kernel

private theorem host017Part01 : certificate.poseBlockScore 8266 poses060To120 = (593482782 : Int) := by decide +kernel

private theorem host017Part02 : certificate.poseBlockScore 8266 poses120To180 = (155626428 : Int) := by decide +kernel

private theorem host017Part03 : certificate.poseBlockScore 8266 poses180To240 = (-56101064 : Int) := by decide +kernel

private theorem host017Part04 : certificate.poseBlockScore 8266 poses240To300 = (-29298148 : Int) := by decide +kernel

private theorem host017Part05 : certificate.poseBlockScore 8266 poses300To360 = (128823512 : Int) := by decide +kernel

private theorem host017Part06 : certificate.poseBlockScore 8266 poses360To420 = (593482782 : Int) := by decide +kernel

private theorem host017Part07 : certificate.poseBlockScore 8266 poses420To480 = (593482782 : Int) := by decide +kernel

private theorem host017Part08 : certificate.poseBlockScore 8266 poses480To540 = (128823512 : Int) := by decide +kernel

private theorem host017Part09 : certificate.poseBlockScore 8266 poses540To600 = (-29298148 : Int) := by decide +kernel

private theorem host017Part10 : certificate.poseBlockScore 8266 poses600To660 = (-56101064 : Int) := by decide +kernel

private theorem host017Part11 : certificate.poseBlockScore 8266 poses660To720 = (155626428 : Int) := by decide +kernel

private theorem host017_le : certificate.rowScore 8266 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host017Part00, host017Part01, host017Part02, host017Part03, host017Part04, host017Part05, host017Part06, host017Part07, host017Part08, host017Part09, host017Part10, host017Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host018Part00 : certificate.poseBlockScore 24604 poses000To060 = (365416588 : Int) := by decide +kernel

private theorem host018Part01 : certificate.poseBlockScore 24604 poses060To120 = (-231024440 : Int) := by decide +kernel

private theorem host018Part02 : certificate.poseBlockScore 24604 poses120To180 = (312231436 : Int) := by decide +kernel

private theorem host018Part03 : certificate.poseBlockScore 24604 poses180To240 = (387434412 : Int) := by decide +kernel

private theorem host018Part04 : certificate.poseBlockScore 24604 poses240To300 = (312231436 : Int) := by decide +kernel

private theorem host018Part05 : certificate.poseBlockScore 24604 poses300To360 = (387434412 : Int) := by decide +kernel

private theorem host018Part06 : certificate.poseBlockScore 24604 poses360To420 = (379184016 : Int) := by decide +kernel

private theorem host018Part07 : certificate.poseBlockScore 24604 poses420To480 = (173071688 : Int) := by decide +kernel

private theorem host018Part08 : certificate.poseBlockScore 24604 poses480To540 = (386848160 : Int) := by decide +kernel

private theorem host018Part09 : certificate.poseBlockScore 24604 poses540To600 = (165407544 : Int) := by decide +kernel

private theorem host018Part10 : certificate.poseBlockScore 24604 poses600To660 = (365416588 : Int) := by decide +kernel

private theorem host018Part11 : certificate.poseBlockScore 24604 poses660To720 = (-231024440 : Int) := by decide +kernel

private theorem host018_le : certificate.rowScore 24604 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host018Part00, host018Part01, host018Part02, host018Part03, host018Part04, host018Part05, host018Part06, host018Part07, host018Part08, host018Part09, host018Part10, host018Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host019Part00 : certificate.poseBlockScore 29248 poses000To060 = (474664556 : Int) := by decide +kernel

private theorem host019Part01 : certificate.poseBlockScore 29248 poses060To120 = (468141104 : Int) := by decide +kernel

private theorem host019Part02 : certificate.poseBlockScore 29248 poses120To180 = (-40130272 : Int) := by decide +kernel

private theorem host019Part03 : certificate.poseBlockScore 29248 poses180To240 = (-308918792 : Int) := by decide +kernel

private theorem host019Part04 : certificate.poseBlockScore 29248 poses240To300 = (-40130272 : Int) := by decide +kernel

private theorem host019Part05 : certificate.poseBlockScore 29248 poses300To360 = (-308918792 : Int) := by decide +kernel

private theorem host019Part06 : certificate.poseBlockScore 29248 poses360To420 = (1773686620 : Int) := by decide +kernel

private theorem host019Part07 : certificate.poseBlockScore 29248 poses420To480 = (1363633580 : Int) := by decide +kernel

private theorem host019Part08 : certificate.poseBlockScore 29248 poses480To540 = (-305385220 : Int) := by decide +kernel

private theorem host019Part09 : certificate.poseBlockScore 29248 poses540To600 = (475020 : Int) := by decide +kernel

private theorem host019Part10 : certificate.poseBlockScore 29248 poses600To660 = (-305385220 : Int) := by decide +kernel

private theorem host019Part11 : certificate.poseBlockScore 29248 poses660To720 = (475020 : Int) := by decide +kernel

private theorem host019_le : certificate.rowScore 29248 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host019Part00, host019Part01, host019Part02, host019Part03, host019Part04, host019Part05, host019Part06, host019Part07, host019Part08, host019Part09, host019Part10, host019Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host020Part00 : certificate.poseBlockScore 29192 poses000To060 = (153142618 : Int) := by decide +kernel

private theorem host020Part01 : certificate.poseBlockScore 29192 poses060To120 = (33597602 : Int) := by decide +kernel

private theorem host020Part02 : certificate.poseBlockScore 29192 poses120To180 = (344775000 : Int) := by decide +kernel

private theorem host020Part03 : certificate.poseBlockScore 29192 poses180To240 = (516528044 : Int) := by decide +kernel

private theorem host020Part04 : certificate.poseBlockScore 29192 poses240To300 = (410135082 : Int) := by decide +kernel

private theorem host020Part05 : certificate.poseBlockScore 29192 poses300To360 = (-223394862 : Int) := by decide +kernel

private theorem host020Part06 : certificate.poseBlockScore 29192 poses360To420 = (177597274 : Int) := by decide +kernel

private theorem host020Part07 : certificate.poseBlockScore 29192 poses420To480 = (-259843296 : Int) := by decide +kernel

private theorem host020Part08 : certificate.poseBlockScore 29192 poses480To540 = (-129024716 : Int) := by decide +kernel

private theorem host020Part09 : certificate.poseBlockScore 29192 poses540To600 = (46778694 : Int) := by decide +kernel

private theorem host020Part10 : certificate.poseBlockScore 29192 poses600To660 = (166368322 : Int) := by decide +kernel

private theorem host020Part11 : certificate.poseBlockScore 29192 poses660To720 = (233641538 : Int) := by decide +kernel

private theorem host020_le : certificate.rowScore 29192 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host020Part00, host020Part01, host020Part02, host020Part03, host020Part04, host020Part05, host020Part06, host020Part07, host020Part08, host020Part09, host020Part10, host020Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host021Part00 : certificate.poseBlockScore 4712 poses000To060 = (-7420708 : Int) := by decide +kernel

private theorem host021Part01 : certificate.poseBlockScore 4712 poses060To120 = (-458811168 : Int) := by decide +kernel

private theorem host021Part02 : certificate.poseBlockScore 4712 poses120To180 = (-36658348 : Int) := by decide +kernel

private theorem host021Part03 : certificate.poseBlockScore 4712 poses180To240 = (94582460 : Int) := by decide +kernel

private theorem host021Part04 : certificate.poseBlockScore 4712 poses240To300 = (-36658348 : Int) := by decide +kernel

private theorem host021Part05 : certificate.poseBlockScore 4712 poses300To360 = (94582460 : Int) := by decide +kernel

private theorem host021Part06 : certificate.poseBlockScore 4712 poses360To420 = (442858688 : Int) := by decide +kernel

private theorem host021Part07 : certificate.poseBlockScore 4712 poses420To480 = (742857944 : Int) := by decide +kernel

private theorem host021Part08 : certificate.poseBlockScore 4712 poses480To540 = (473561832 : Int) := by decide +kernel

private theorem host021Part09 : certificate.poseBlockScore 4712 poses540To600 = (763597120 : Int) := by decide +kernel

private theorem host021Part10 : certificate.poseBlockScore 4712 poses600To660 = (367811360 : Int) := by decide +kernel

private theorem host021Part11 : certificate.poseBlockScore 4712 poses660To720 = (331981400 : Int) := by decide +kernel

private theorem host021_le : certificate.rowScore 4712 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host021Part00, host021Part01, host021Part02, host021Part03, host021Part04, host021Part05, host021Part06, host021Part07, host021Part08, host021Part09, host021Part10, host021Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host022Part00 : certificate.poseBlockScore 4776 poses000To060 = (-310222118 : Int) := by decide +kernel

private theorem host022Part01 : certificate.poseBlockScore 4776 poses060To120 = (1125726278 : Int) := by decide +kernel

private theorem host022Part02 : certificate.poseBlockScore 4776 poses120To180 = (-2136560 : Int) := by decide +kernel

private theorem host022Part03 : certificate.poseBlockScore 4776 poses180To240 = (-203075848 : Int) := by decide +kernel

private theorem host022Part04 : certificate.poseBlockScore 4776 poses240To300 = (112634676 : Int) := by decide +kernel

private theorem host022Part05 : certificate.poseBlockScore 4776 poses300To360 = (560876196 : Int) := by decide +kernel

private theorem host022Part06 : certificate.poseBlockScore 4776 poses360To420 = (178953022 : Int) := by decide +kernel

private theorem host022Part07 : certificate.poseBlockScore 4776 poses420To480 = (-384165430 : Int) := by decide +kernel

private theorem host022Part08 : certificate.poseBlockScore 4776 poses480To540 = (-396561582 : Int) := by decide +kernel

private theorem host022Part09 : certificate.poseBlockScore 4776 poses540To600 = (1122967894 : Int) := by decide +kernel

private theorem host022Part10 : certificate.poseBlockScore 4776 poses600To660 = (482080448 : Int) := by decide +kernel

private theorem host022Part11 : certificate.poseBlockScore 4776 poses660To720 = (485516116 : Int) := by decide +kernel

private theorem host022_le : certificate.rowScore 4776 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host022Part00, host022Part01, host022Part02, host022Part03, host022Part04, host022Part05, host022Part06, host022Part07, host022Part08, host022Part09, host022Part10, host022Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host023Part00 : certificate.poseBlockScore 4649 poses000To060 = (388861118 : Int) := by decide +kernel

private theorem host023Part01 : certificate.poseBlockScore 4649 poses060To120 = (-37625866 : Int) := by decide +kernel

private theorem host023Part02 : certificate.poseBlockScore 4649 poses120To180 = (-395995952 : Int) := by decide +kernel

private theorem host023Part03 : certificate.poseBlockScore 4649 poses180To240 = (747231204 : Int) := by decide +kernel

private theorem host023Part04 : certificate.poseBlockScore 4649 poses240To300 = (-226162500 : Int) := by decide +kernel

private theorem host023Part05 : certificate.poseBlockScore 4649 poses300To360 = (577397752 : Int) := by decide +kernel

private theorem host023Part06 : certificate.poseBlockScore 4649 poses360To420 = (388861118 : Int) := by decide +kernel

private theorem host023Part07 : certificate.poseBlockScore 4649 poses420To480 = (-37625866 : Int) := by decide +kernel

private theorem host023Part08 : certificate.poseBlockScore 4649 poses480To540 = (1003884736 : Int) := by decide +kernel

private theorem host023Part09 : certificate.poseBlockScore 4649 poses540To600 = (-652649484 : Int) := by decide +kernel

private theorem host023Part10 : certificate.poseBlockScore 4649 poses600To660 = (507500800 : Int) := by decide +kernel

private theorem host023Part11 : certificate.poseBlockScore 4649 poses660To720 = (507500800 : Int) := by decide +kernel

private theorem host023_le : certificate.rowScore 4649 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host023Part00, host023Part01, host023Part02, host023Part03, host023Part04, host023Part05, host023Part06, host023Part07, host023Part08, host023Part09, host023Part10, host023Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows016To024_checked : certificate.checkRows [20528, 8266, 24604, 29248, 29192, 4712, 4776, 4649] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host016_le
  · exact host017_le
  · exact host018_le
  · exact host019_le
  · exact host020_le
  · exact host021_le
  · exact host022_le
  · exact host023_le

end Jacobson.Certificate.InducedPentagon
