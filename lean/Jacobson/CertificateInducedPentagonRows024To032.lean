import Jacobson.CertificateInducedPentagonData
import Jacobson.CertificateInducedPentagonFast

namespace Jacobson.Certificate.InducedPentagon

open Flags

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host024Part00 : certificate.poseBlockScore 26896 poses000To060 = (-288616360 : Int) := by decide +kernel

private theorem host024Part01 : certificate.poseBlockScore 26896 poses060To120 = (178120288 : Int) := by decide +kernel

private theorem host024Part02 : certificate.poseBlockScore 26896 poses120To180 = (-288616360 : Int) := by decide +kernel

private theorem host024Part03 : certificate.poseBlockScore 26896 poses180To240 = (178120288 : Int) := by decide +kernel

private theorem host024Part04 : certificate.poseBlockScore 26896 poses240To300 = (-288616360 : Int) := by decide +kernel

private theorem host024Part05 : certificate.poseBlockScore 26896 poses300To360 = (178120288 : Int) := by decide +kernel

private theorem host024Part06 : certificate.poseBlockScore 26896 poses360To420 = (-288616360 : Int) := by decide +kernel

private theorem host024Part07 : certificate.poseBlockScore 26896 poses420To480 = (178120288 : Int) := by decide +kernel

private theorem host024Part08 : certificate.poseBlockScore 26896 poses480To540 = (-288616360 : Int) := by decide +kernel

private theorem host024Part09 : certificate.poseBlockScore 26896 poses540To600 = (178120288 : Int) := by decide +kernel

private theorem host024Part10 : certificate.poseBlockScore 26896 poses600To660 = (1662437100 : Int) := by decide +kernel

private theorem host024Part11 : certificate.poseBlockScore 26896 poses660To720 = (1662437100 : Int) := by decide +kernel

private theorem host024_le : certificate.rowScore 26896 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host024Part00, host024Part01, host024Part02, host024Part03, host024Part04, host024Part05, host024Part06, host024Part07, host024Part08, host024Part09, host024Part10, host024Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host025Part00 : certificate.poseBlockScore 929 poses000To060 = (-426967700 : Int) := by decide +kernel

private theorem host025Part01 : certificate.poseBlockScore 929 poses060To120 = (-134699320 : Int) := by decide +kernel

private theorem host025Part02 : certificate.poseBlockScore 929 poses120To180 = (3236677812 : Int) := by decide +kernel

private theorem host025Part03 : certificate.poseBlockScore 929 poses180To240 = (-1471645596 : Int) := by decide +kernel

private theorem host025Part04 : certificate.poseBlockScore 929 poses240To300 = (3761741772 : Int) := by decide +kernel

private theorem host025Part05 : certificate.poseBlockScore 929 poses300To360 = (-623001036 : Int) := by decide +kernel

private theorem host025Part06 : certificate.poseBlockScore 929 poses360To420 = (-820647376 : Int) := by decide +kernel

private theorem host025Part07 : certificate.poseBlockScore 929 poses420To480 = (374757508 : Int) := by decide +kernel

private theorem host025Part08 : certificate.poseBlockScore 929 poses480To540 = (-426967700 : Int) := by decide +kernel

private theorem host025Part09 : certificate.poseBlockScore 929 poses540To600 = (-134699320 : Int) := by decide +kernel

private theorem host025Part10 : certificate.poseBlockScore 929 poses600To660 = (-426967700 : Int) := by decide +kernel

private theorem host025Part11 : certificate.poseBlockScore 929 poses660To720 = (-134699320 : Int) := by decide +kernel

private theorem host025_le : certificate.rowScore 929 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host025Part00, host025Part01, host025Part02, host025Part03, host025Part04, host025Part05, host025Part06, host025Part07, host025Part08, host025Part09, host025Part10, host025Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host026Part00 : certificate.poseBlockScore 12295 poses000To060 = (2244476668 : Int) := by decide +kernel

private theorem host026Part01 : certificate.poseBlockScore 12295 poses060To120 = (-1384042168 : Int) := by decide +kernel

private theorem host026Part02 : certificate.poseBlockScore 12295 poses120To180 = (120870204 : Int) := by decide +kernel

private theorem host026Part03 : certificate.poseBlockScore 12295 poses180To240 = (142139540 : Int) := by decide +kernel

private theorem host026Part04 : certificate.poseBlockScore 12295 poses240To300 = (120870204 : Int) := by decide +kernel

private theorem host026Part05 : certificate.poseBlockScore 12295 poses300To360 = (142139540 : Int) := by decide +kernel

private theorem host026Part06 : certificate.poseBlockScore 12295 poses360To420 = (-1384042168 : Int) := by decide +kernel

private theorem host026Part07 : certificate.poseBlockScore 12295 poses420To480 = (2244476668 : Int) := by decide +kernel

private theorem host026Part08 : certificate.poseBlockScore 12295 poses480To540 = (490604152 : Int) := by decide +kernel

private theorem host026Part09 : certificate.poseBlockScore 12295 poses540To600 = (-227594408 : Int) := by decide +kernel

private theorem host026Part10 : certificate.poseBlockScore 12295 poses600To660 = (490604152 : Int) := by decide +kernel

private theorem host026Part11 : certificate.poseBlockScore 12295 poses660To720 = (-227594408 : Int) := by decide +kernel

private theorem host026_le : certificate.rowScore 12295 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host026Part00, host026Part01, host026Part02, host026Part03, host026Part04, host026Part05, host026Part06, host026Part07, host026Part08, host026Part09, host026Part10, host026Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host027Part00 : certificate.poseBlockScore 9313 poses000To060 = (1175816804 : Int) := by decide +kernel

private theorem host027Part01 : certificate.poseBlockScore 9313 poses060To120 = (179138384 : Int) := by decide +kernel

private theorem host027Part02 : certificate.poseBlockScore 9313 poses120To180 = (1644930852 : Int) := by decide +kernel

private theorem host027Part03 : certificate.poseBlockScore 9313 poses180To240 = (-220299640 : Int) := by decide +kernel

private theorem host027Part04 : certificate.poseBlockScore 9313 poses240To300 = (-1401150 : Int) := by decide +kernel

private theorem host027Part05 : certificate.poseBlockScore 9313 poses300To360 = (-312520626 : Int) := by decide +kernel

private theorem host027Part06 : certificate.poseBlockScore 9313 poses360To420 = (-20811986 : Int) := by decide +kernel

private theorem host027Part07 : certificate.poseBlockScore 9313 poses420To480 = (-293109790 : Int) := by decide +kernel

private theorem host027Part08 : certificate.poseBlockScore 9313 poses480To540 = (-693172842 : Int) := by decide +kernel

private theorem host027Part09 : certificate.poseBlockScore 9313 poses540To600 = (297726258 : Int) := by decide +kernel

private theorem host027Part10 : certificate.poseBlockScore 9313 poses600To660 = (-454549522 : Int) := by decide +kernel

private theorem host027Part11 : certificate.poseBlockScore 9313 poses660To720 = (59102938 : Int) := by decide +kernel

private theorem host027_le : certificate.rowScore 9313 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host027Part00, host027Part01, host027Part02, host027Part03, host027Part04, host027Part05, host027Part06, host027Part07, host027Part08, host027Part09, host027Part10, host027Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host028Part00 : certificate.poseBlockScore 4696 poses000To060 = (-27008952 : Int) := by decide +kernel

private theorem host028Part01 : certificate.poseBlockScore 4696 poses060To120 = (146741714 : Int) := by decide +kernel

private theorem host028Part02 : certificate.poseBlockScore 4696 poses120To180 = (181975046 : Int) := by decide +kernel

private theorem host028Part03 : certificate.poseBlockScore 4696 poses180To240 = (94212724 : Int) := by decide +kernel

private theorem host028Part04 : certificate.poseBlockScore 4696 poses240To300 = (181975046 : Int) := by decide +kernel

private theorem host028Part05 : certificate.poseBlockScore 4696 poses300To360 = (94212724 : Int) := by decide +kernel

private theorem host028Part06 : certificate.poseBlockScore 4696 poses360To420 = (348658864 : Int) := by decide +kernel

private theorem host028Part07 : certificate.poseBlockScore 4696 poses420To480 = (-498556340 : Int) := by decide +kernel

private theorem host028Part08 : certificate.poseBlockScore 4696 poses480To540 = (-940552720 : Int) := by decide +kernel

private theorem host028Part09 : certificate.poseBlockScore 4696 poses540To600 = (193683894 : Int) := by decide +kernel

private theorem host028Part10 : certificate.poseBlockScore 4696 poses600To660 = (396985768 : Int) := by decide +kernel

private theorem host028Part11 : certificate.poseBlockScore 4696 poses660To720 = (-526411956 : Int) := by decide +kernel

private theorem host028_le : certificate.rowScore 4696 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host028Part00, host028Part01, host028Part02, host028Part03, host028Part04, host028Part05, host028Part06, host028Part07, host028Part08, host028Part09, host028Part10, host028Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host029Part00 : certificate.poseBlockScore 16993 poses000To060 = (127271568 : Int) := by decide +kernel

private theorem host029Part01 : certificate.poseBlockScore 16993 poses060To120 = (196141912 : Int) := by decide +kernel

private theorem host029Part02 : certificate.poseBlockScore 16993 poses120To180 = (750794212 : Int) := by decide +kernel

private theorem host029Part03 : certificate.poseBlockScore 16993 poses180To240 = (282783220 : Int) := by decide +kernel

private theorem host029Part04 : certificate.poseBlockScore 16993 poses240To300 = (-221124960 : Int) := by decide +kernel

private theorem host029Part05 : certificate.poseBlockScore 16993 poses300To360 = (164986900 : Int) := by decide +kernel

private theorem host029Part06 : certificate.poseBlockScore 16993 poses360To420 = (-264800440 : Int) := by decide +kernel

private theorem host029Part07 : certificate.poseBlockScore 16993 poses420To480 = (208662380 : Int) := by decide +kernel

private theorem host029Part08 : certificate.poseBlockScore 16993 poses480To540 = (292121804 : Int) := by decide +kernel

private theorem host029Part09 : certificate.poseBlockScore 16993 poses540To600 = (471616064 : Int) := by decide +kernel

private theorem host029Part10 : certificate.poseBlockScore 16993 poses600To660 = (292121804 : Int) := by decide +kernel

private theorem host029Part11 : certificate.poseBlockScore 16993 poses660To720 = (471616064 : Int) := by decide +kernel

private theorem host029_le : certificate.rowScore 16993 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host029Part00, host029Part01, host029Part02, host029Part03, host029Part04, host029Part05, host029Part06, host029Part07, host029Part08, host029Part09, host029Part10, host029Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host030Part00 : certificate.poseBlockScore 21009 poses000To060 = (-58682596 : Int) := by decide +kernel

private theorem host030Part01 : certificate.poseBlockScore 21009 poses060To120 = (-228548180 : Int) := by decide +kernel

private theorem host030Part02 : certificate.poseBlockScore 21009 poses120To180 = (-118922484 : Int) := by decide +kernel

private theorem host030Part03 : certificate.poseBlockScore 21009 poses180To240 = (-30147710 : Int) := by decide +kernel

private theorem host030Part04 : certificate.poseBlockScore 21009 poses240To300 = (115189052 : Int) := by decide +kernel

private theorem host030Part05 : certificate.poseBlockScore 21009 poses300To360 = (-264259246 : Int) := by decide +kernel

private theorem host030Part06 : certificate.poseBlockScore 21009 poses360To420 = (-58682596 : Int) := by decide +kernel

private theorem host030Part07 : certificate.poseBlockScore 21009 poses420To480 = (-228548180 : Int) := by decide +kernel

private theorem host030Part08 : certificate.poseBlockScore 21009 poses480To540 = (-24978508 : Int) := by decide +kernel

private theorem host030Part09 : certificate.poseBlockScore 21009 poses540To600 = (-440468584 : Int) := by decide +kernel

private theorem host030Part10 : certificate.poseBlockScore 21009 poses600To660 = (-334288126 : Int) := by decide +kernel

private theorem host030Part11 : certificate.poseBlockScore 21009 poses660To720 = (-131158966 : Int) := by decide +kernel

private theorem host030_le : certificate.rowScore 21009 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host030Part00, host030Part01, host030Part02, host030Part03, host030Part04, host030Part05, host030Part06, host030Part07, host030Part08, host030Part09, host030Part10, host030Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host031Part00 : certificate.poseBlockScore 6412 poses000To060 = (216059332 : Int) := by decide +kernel

private theorem host031Part01 : certificate.poseBlockScore 6412 poses060To120 = (199821580 : Int) := by decide +kernel

private theorem host031Part02 : certificate.poseBlockScore 6412 poses120To180 = (160655952 : Int) := by decide +kernel

private theorem host031Part03 : certificate.poseBlockScore 6412 poses180To240 = (-26760480 : Int) := by decide +kernel

private theorem host031Part04 : certificate.poseBlockScore 6412 poses240To300 = (160655952 : Int) := by decide +kernel

private theorem host031Part05 : certificate.poseBlockScore 6412 poses300To360 = (-26760480 : Int) := by decide +kernel

private theorem host031Part06 : certificate.poseBlockScore 6412 poses360To420 = (216059332 : Int) := by decide +kernel

private theorem host031Part07 : certificate.poseBlockScore 6412 poses420To480 = (199821580 : Int) := by decide +kernel

private theorem host031Part08 : certificate.poseBlockScore 6412 poses480To540 = (216059332 : Int) := by decide +kernel

private theorem host031Part09 : certificate.poseBlockScore 6412 poses540To600 = (199821580 : Int) := by decide +kernel

private theorem host031Part10 : certificate.poseBlockScore 6412 poses600To660 = (857121408 : Int) := by decide +kernel

private theorem host031Part11 : certificate.poseBlockScore 6412 poses660To720 = (399181728 : Int) := by decide +kernel

private theorem host031_le : certificate.rowScore 6412 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host031Part00, host031Part01, host031Part02, host031Part03, host031Part04, host031Part05, host031Part06, host031Part07, host031Part08, host031Part09, host031Part10, host031Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows024To032_checked : certificate.checkRows [26896, 929, 12295, 9313, 4696, 16993, 21009, 6412] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host024_le
  · exact host025_le
  · exact host026_le
  · exact host027_le
  · exact host028_le
  · exact host029_le
  · exact host030_le
  · exact host031_le

end Jacobson.Certificate.InducedPentagon
