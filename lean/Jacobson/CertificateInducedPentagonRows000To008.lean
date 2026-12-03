import Jacobson.CertificateInducedPentagonData
import Jacobson.CertificateInducedPentagonFast

namespace Jacobson.Certificate.InducedPentagon

open Flags

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host000Part00 : certificate.poseBlockScore 0 poses000To060 = (230921280 : Int) := by decide +kernel

private theorem host000Part01 : certificate.poseBlockScore 0 poses060To120 = (230921280 : Int) := by decide +kernel

private theorem host000Part02 : certificate.poseBlockScore 0 poses120To180 = (230921280 : Int) := by decide +kernel

private theorem host000Part03 : certificate.poseBlockScore 0 poses180To240 = (230921280 : Int) := by decide +kernel

private theorem host000Part04 : certificate.poseBlockScore 0 poses240To300 = (230921280 : Int) := by decide +kernel

private theorem host000Part05 : certificate.poseBlockScore 0 poses300To360 = (230921280 : Int) := by decide +kernel

private theorem host000Part06 : certificate.poseBlockScore 0 poses360To420 = (230921280 : Int) := by decide +kernel

private theorem host000Part07 : certificate.poseBlockScore 0 poses420To480 = (230921280 : Int) := by decide +kernel

private theorem host000Part08 : certificate.poseBlockScore 0 poses480To540 = (230921280 : Int) := by decide +kernel

private theorem host000Part09 : certificate.poseBlockScore 0 poses540To600 = (230921280 : Int) := by decide +kernel

private theorem host000Part10 : certificate.poseBlockScore 0 poses600To660 = (230921280 : Int) := by decide +kernel

private theorem host000Part11 : certificate.poseBlockScore 0 poses660To720 = (230921280 : Int) := by decide +kernel

private theorem host000_le : certificate.rowScore 0 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host000Part00, host000Part01, host000Part02, host000Part03, host000Part04, host000Part05, host000Part06, host000Part07, host000Part08, host000Part09, host000Part10, host000Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host001Part00 : certificate.poseBlockScore 16384 poses000To060 = (219625780 : Int) := by decide +kernel

private theorem host001Part01 : certificate.poseBlockScore 16384 poses060To120 = (208063244 : Int) := by decide +kernel

private theorem host001Part02 : certificate.poseBlockScore 16384 poses120To180 = (219625780 : Int) := by decide +kernel

private theorem host001Part03 : certificate.poseBlockScore 16384 poses180To240 = (208063244 : Int) := by decide +kernel

private theorem host001Part04 : certificate.poseBlockScore 16384 poses240To300 = (219625780 : Int) := by decide +kernel

private theorem host001Part05 : certificate.poseBlockScore 16384 poses300To360 = (208063244 : Int) := by decide +kernel

private theorem host001Part06 : certificate.poseBlockScore 16384 poses360To420 = (219625780 : Int) := by decide +kernel

private theorem host001Part07 : certificate.poseBlockScore 16384 poses420To480 = (208063244 : Int) := by decide +kernel

private theorem host001Part08 : certificate.poseBlockScore 16384 poses480To540 = (205172484 : Int) := by decide +kernel

private theorem host001Part09 : certificate.poseBlockScore 16384 poses540To600 = (325440228 : Int) := by decide +kernel

private theorem host001Part10 : certificate.poseBlockScore 16384 poses600To660 = (205172484 : Int) := by decide +kernel

private theorem host001Part11 : certificate.poseBlockScore 16384 poses660To720 = (325440228 : Int) := by decide +kernel

private theorem host001_le : certificate.rowScore 16384 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host001Part00, host001Part01, host001Part02, host001Part03, host001Part04, host001Part05, host001Part06, host001Part07, host001Part08, host001Part09, host001Part10, host001Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host002Part00 : certificate.poseBlockScore 16388 poses000To060 = (256802480 : Int) := by decide +kernel

private theorem host002Part01 : certificate.poseBlockScore 16388 poses060To120 = (246195604 : Int) := by decide +kernel

private theorem host002Part02 : certificate.poseBlockScore 16388 poses120To180 = (197815312 : Int) := by decide +kernel

private theorem host002Part03 : certificate.poseBlockScore 16388 poses180To240 = (182400840 : Int) := by decide +kernel

private theorem host002Part04 : certificate.poseBlockScore 16388 poses240To300 = (197815312 : Int) := by decide +kernel

private theorem host002Part05 : certificate.poseBlockScore 16388 poses300To360 = (182400840 : Int) := by decide +kernel

private theorem host002Part06 : certificate.poseBlockScore 16388 poses360To420 = (256802480 : Int) := by decide +kernel

private theorem host002Part07 : certificate.poseBlockScore 16388 poses420To480 = (246195604 : Int) := by decide +kernel

private theorem host002Part08 : certificate.poseBlockScore 16388 poses480To540 = (180658172 : Int) := by decide +kernel

private theorem host002Part09 : certificate.poseBlockScore 16388 poses540To600 = (322339912 : Int) := by decide +kernel

private theorem host002Part10 : certificate.poseBlockScore 16388 poses600To660 = (180658172 : Int) := by decide +kernel

private theorem host002Part11 : certificate.poseBlockScore 16388 poses660To720 = (322339912 : Int) := by decide +kernel

private theorem host002_le : certificate.rowScore 16388 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host002Part00, host002Part01, host002Part02, host002Part03, host002Part04, host002Part05, host002Part06, host002Part07, host002Part08, host002Part09, host002Part10, host002Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host003Part00 : certificate.poseBlockScore 96 poses000To060 = (291917516 : Int) := by decide +kernel

private theorem host003Part01 : certificate.poseBlockScore 96 poses060To120 = (223596200 : Int) := by decide +kernel

private theorem host003Part02 : certificate.poseBlockScore 96 poses120To180 = (971024136 : Int) := by decide +kernel

private theorem host003Part03 : certificate.poseBlockScore 96 poses180To240 = (152939748 : Int) := by decide +kernel

private theorem host003Part04 : certificate.poseBlockScore 96 poses240To300 = (-125439088 : Int) := by decide +kernel

private theorem host003Part05 : certificate.poseBlockScore 96 poses300To360 = (176161204 : Int) := by decide +kernel

private theorem host003Part06 : certificate.poseBlockScore 96 poses360To420 = (-227265668 : Int) := by decide +kernel

private theorem host003Part07 : certificate.poseBlockScore 96 poses420To480 = (277987784 : Int) := by decide +kernel

private theorem host003Part08 : certificate.poseBlockScore 96 poses480To540 = (291917516 : Int) := by decide +kernel

private theorem host003Part09 : certificate.poseBlockScore 96 poses540To600 = (223596200 : Int) := by decide +kernel

private theorem host003Part10 : certificate.poseBlockScore 96 poses600To660 = (291917516 : Int) := by decide +kernel

private theorem host003Part11 : certificate.poseBlockScore 96 poses660To720 = (223596200 : Int) := by decide +kernel

private theorem host003_le : certificate.rowScore 96 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host003Part00, host003Part01, host003Part02, host003Part03, host003Part04, host003Part05, host003Part06, host003Part07, host003Part08, host003Part09, host003Part10, host003Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host004Part00 : certificate.poseBlockScore 608 poses000To060 = (323661316 : Int) := by decide +kernel

private theorem host004Part01 : certificate.poseBlockScore 608 poses060To120 = (226763192 : Int) := by decide +kernel

private theorem host004Part02 : certificate.poseBlockScore 608 poses120To180 = (188085556 : Int) := by decide +kernel

private theorem host004Part03 : certificate.poseBlockScore 608 poses180To240 = (185443892 : Int) := by decide +kernel

private theorem host004Part04 : certificate.poseBlockScore 608 poses240To300 = (188085556 : Int) := by decide +kernel

private theorem host004Part05 : certificate.poseBlockScore 608 poses300To360 = (185443892 : Int) := by decide +kernel

private theorem host004Part06 : certificate.poseBlockScore 608 poses360To420 = (49198420 : Int) := by decide +kernel

private theorem host004Part07 : certificate.poseBlockScore 608 poses420To480 = (324331028 : Int) := by decide +kernel

private theorem host004Part08 : certificate.poseBlockScore 608 poses480To540 = (323661316 : Int) := by decide +kernel

private theorem host004Part09 : certificate.poseBlockScore 608 poses540To600 = (226763192 : Int) := by decide +kernel

private theorem host004Part10 : certificate.poseBlockScore 608 poses600To660 = (323661316 : Int) := by decide +kernel

private theorem host004Part11 : certificate.poseBlockScore 608 poses660To720 = (226763192 : Int) := by decide +kernel

private theorem host004_le : certificate.rowScore 608 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host004Part00, host004Part01, host004Part02, host004Part03, host004Part04, host004Part05, host004Part06, host004Part07, host004Part08, host004Part09, host004Part10, host004Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host005Part00 : certificate.poseBlockScore 28 poses000To060 = (411322684 : Int) := by decide +kernel

private theorem host005Part01 : certificate.poseBlockScore 28 poses060To120 = (6206288 : Int) := by decide +kernel

private theorem host005Part02 : certificate.poseBlockScore 28 poses120To180 = (282005504 : Int) := by decide +kernel

private theorem host005Part03 : certificate.poseBlockScore 28 poses180To240 = (350803828 : Int) := by decide +kernel

private theorem host005Part04 : certificate.poseBlockScore 28 poses240To300 = (282005504 : Int) := by decide +kernel

private theorem host005Part05 : certificate.poseBlockScore 28 poses300To360 = (350803828 : Int) := by decide +kernel

private theorem host005Part06 : certificate.poseBlockScore 28 poses360To420 = (425904832 : Int) := by decide +kernel

private theorem host005Part07 : certificate.poseBlockScore 28 poses420To480 = (-62938080 : Int) := by decide +kernel

private theorem host005Part08 : certificate.poseBlockScore 28 poses480To540 = (230582312 : Int) := by decide +kernel

private theorem host005Part09 : certificate.poseBlockScore 28 poses540To600 = (132384440 : Int) := by decide +kernel

private theorem host005Part10 : certificate.poseBlockScore 28 poses600To660 = (230582312 : Int) := by decide +kernel

private theorem host005Part11 : certificate.poseBlockScore 28 poses660To720 = (132384440 : Int) := by decide +kernel

private theorem host005_le : certificate.rowScore 28 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host005Part00, host005Part01, host005Part02, host005Part03, host005Part04, host005Part05, host005Part06, host005Part07, host005Part08, host005Part09, host005Part10, host005Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host006Part00 : certificate.poseBlockScore 20496 poses000To060 = (249093512 : Int) := by decide +kernel

private theorem host006Part01 : certificate.poseBlockScore 20496 poses060To120 = (-435722092 : Int) := by decide +kernel

private theorem host006Part02 : certificate.poseBlockScore 20496 poses120To180 = (239427728 : Int) := by decide +kernel

private theorem host006Part03 : certificate.poseBlockScore 20496 poses180To240 = (329199696 : Int) := by decide +kernel

private theorem host006Part04 : certificate.poseBlockScore 20496 poses240To300 = (239427728 : Int) := by decide +kernel

private theorem host006Part05 : certificate.poseBlockScore 20496 poses300To360 = (329199696 : Int) := by decide +kernel

private theorem host006Part06 : certificate.poseBlockScore 20496 poses360To420 = (249093512 : Int) := by decide +kernel

private theorem host006Part07 : certificate.poseBlockScore 20496 poses420To480 = (-435722092 : Int) := by decide +kernel

private theorem host006Part08 : certificate.poseBlockScore 20496 poses480To540 = (140148220 : Int) := by decide +kernel

private theorem host006Part09 : certificate.poseBlockScore 20496 poses540To600 = (864036888 : Int) := by decide +kernel

private theorem host006Part10 : certificate.poseBlockScore 20496 poses600To660 = (173623336 : Int) := by decide +kernel

private theorem host006Part11 : certificate.poseBlockScore 20496 poses660To720 = (830561772 : Int) := by decide +kernel

private theorem host006_le : certificate.rowScore 20496 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host006Part00, host006Part01, host006Part02, host006Part03, host006Part04, host006Part05, host006Part06, host006Part07, host006Part08, host006Part09, host006Part10, host006Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host007Part00 : certificate.poseBlockScore 6400 poses000To060 = (233395488 : Int) := by decide +kernel

private theorem host007Part01 : certificate.poseBlockScore 6400 poses060To120 = (213886088 : Int) := by decide +kernel

private theorem host007Part02 : certificate.poseBlockScore 6400 poses120To180 = (67237876 : Int) := by decide +kernel

private theorem host007Part03 : certificate.poseBlockScore 6400 poses180To240 = (-58916192 : Int) := by decide +kernel

private theorem host007Part04 : certificate.poseBlockScore 6400 poses240To300 = (67237876 : Int) := by decide +kernel

private theorem host007Part05 : certificate.poseBlockScore 6400 poses300To360 = (-58916192 : Int) := by decide +kernel

private theorem host007Part06 : certificate.poseBlockScore 6400 poses360To420 = (233963040 : Int) := by decide +kernel

private theorem host007Part07 : certificate.poseBlockScore 6400 poses420To480 = (378992516 : Int) := by decide +kernel

private theorem host007Part08 : certificate.poseBlockScore 6400 poses480To540 = (320245820 : Int) := by decide +kernel

private theorem host007Part09 : certificate.poseBlockScore 6400 poses540To600 = (292709736 : Int) := by decide +kernel

private theorem host007Part10 : certificate.poseBlockScore 6400 poses600To660 = (806183552 : Int) := by decide +kernel

private theorem host007Part11 : certificate.poseBlockScore 6400 poses660To720 = (276343784 : Int) := by decide +kernel

private theorem host007_le : certificate.rowScore 6400 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host007Part00, host007Part01, host007Part02, host007Part03, host007Part04, host007Part05, host007Part06, host007Part07, host007Part08, host007Part09, host007Part10, host007Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows000To008_checked : certificate.checkRows [0, 16384, 16388, 96, 608, 28, 20496, 6400] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host000_le
  · exact host001_le
  · exact host002_le
  · exact host003_le
  · exact host004_le
  · exact host005_le
  · exact host006_le
  · exact host007_le

end Jacobson.Certificate.InducedPentagon
