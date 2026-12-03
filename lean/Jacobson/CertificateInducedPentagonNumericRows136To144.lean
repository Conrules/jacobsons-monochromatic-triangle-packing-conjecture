import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host136Part00 : certificate.poseBlockScore 22390 poses000To060 = (495862416 : Int) := by decide +kernel

private theorem host136Part01 : certificate.poseBlockScore 22390 poses060To120 = (80717648 : Int) := by decide +kernel

private theorem host136Part02 : certificate.poseBlockScore 22390 poses120To180 = (495862416 : Int) := by decide +kernel

private theorem host136Part03 : certificate.poseBlockScore 22390 poses180To240 = (80717648 : Int) := by decide +kernel

private theorem host136Part04 : certificate.poseBlockScore 22390 poses240To300 = (440653868 : Int) := by decide +kernel

private theorem host136Part05 : certificate.poseBlockScore 22390 poses300To360 = (-49062404 : Int) := by decide +kernel

private theorem host136Part06 : certificate.poseBlockScore 22390 poses360To420 = (281697492 : Int) := by decide +kernel

private theorem host136Part07 : certificate.poseBlockScore 22390 poses420To480 = (109893972 : Int) := by decide +kernel

private theorem host136Part08 : certificate.poseBlockScore 22390 poses480To540 = (495862416 : Int) := by decide +kernel

private theorem host136Part09 : certificate.poseBlockScore 22390 poses540To600 = (80717648 : Int) := by decide +kernel

private theorem host136Part10 : certificate.poseBlockScore 22390 poses600To660 = (-124557812 : Int) := by decide +kernel

private theorem host136Part11 : certificate.poseBlockScore 22390 poses660To720 = (383371508 : Int) := by decide +kernel

private theorem host136_le : certificate.rowScore 22390 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host136Part00, host136Part01, host136Part02, host136Part03, host136Part04, host136Part05, host136Part06, host136Part07, host136Part08, host136Part09, host136Part10, host136Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host137Part00 : certificate.poseBlockScore 30963 poses000To060 = (328661326 : Int) := by decide +kernel

private theorem host137Part01 : certificate.poseBlockScore 30963 poses060To120 = (296113178 : Int) := by decide +kernel

private theorem host137Part02 : certificate.poseBlockScore 30963 poses120To180 = (-8462580 : Int) := by decide +kernel

private theorem host137Part03 : certificate.poseBlockScore 30963 poses180To240 = (144780348 : Int) := by decide +kernel

private theorem host137Part04 : certificate.poseBlockScore 30963 poses240To300 = (328661326 : Int) := by decide +kernel

private theorem host137Part05 : certificate.poseBlockScore 30963 poses300To360 = (296113178 : Int) := by decide +kernel

private theorem host137Part06 : certificate.poseBlockScore 30963 poses360To420 = (296113178 : Int) := by decide +kernel

private theorem host137Part07 : certificate.poseBlockScore 30963 poses420To480 = (328661326 : Int) := by decide +kernel

private theorem host137Part08 : certificate.poseBlockScore 30963 poses480To540 = (312387252 : Int) := by decide +kernel

private theorem host137Part09 : certificate.poseBlockScore 30963 poses540To600 = (312387252 : Int) := by decide +kernel

private theorem host137Part10 : certificate.poseBlockScore 30963 poses600To660 = (313186546 : Int) := by decide +kernel

private theorem host137Part11 : certificate.poseBlockScore 30963 poses660To720 = (-176868778 : Int) := by decide +kernel

private theorem host137_le : certificate.rowScore 30963 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host137Part00, host137Part01, host137Part02, host137Part03, host137Part04, host137Part05, host137Part06, host137Part07, host137Part08, host137Part09, host137Part10, host137Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host138Part00 : certificate.poseBlockScore 6127 poses000To060 = (109384504 : Int) := by decide +kernel

private theorem host138Part01 : certificate.poseBlockScore 6127 poses060To120 = (-280717312 : Int) := by decide +kernel

private theorem host138Part02 : certificate.poseBlockScore 6127 poses120To180 = (2458493568 : Int) := by decide +kernel

private theorem host138Part03 : certificate.poseBlockScore 6127 poses180To240 = (1576759152 : Int) := by decide +kernel

private theorem host138Part04 : certificate.poseBlockScore 6127 poses240To300 = (109384504 : Int) := by decide +kernel

private theorem host138Part05 : certificate.poseBlockScore 6127 poses300To360 = (-280717312 : Int) := by decide +kernel

private theorem host138Part06 : certificate.poseBlockScore 6127 poses360To420 = (109384504 : Int) := by decide +kernel

private theorem host138Part07 : certificate.poseBlockScore 6127 poses420To480 = (-280717312 : Int) := by decide +kernel

private theorem host138Part08 : certificate.poseBlockScore 6127 poses480To540 = (109384504 : Int) := by decide +kernel

private theorem host138Part09 : certificate.poseBlockScore 6127 poses540To600 = (-280717312 : Int) := by decide +kernel

private theorem host138Part10 : certificate.poseBlockScore 6127 poses600To660 = (-25830540 : Int) := by decide +kernel

private theorem host138Part11 : certificate.poseBlockScore 6127 poses660To720 = (-551634732 : Int) := by decide +kernel

private theorem host138_le : certificate.rowScore 6127 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host138Part00, host138Part01, host138Part02, host138Part03, host138Part04, host138Part05, host138Part06, host138Part07, host138Part08, host138Part09, host138Part10, host138Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host139Part00 : certificate.poseBlockScore 12263 poses000To060 = (232191456 : Int) := by decide +kernel

private theorem host139Part01 : certificate.poseBlockScore 12263 poses060To120 = (-48229228 : Int) := by decide +kernel

private theorem host139Part02 : certificate.poseBlockScore 12263 poses120To180 = (32343808 : Int) := by decide +kernel

private theorem host139Part03 : certificate.poseBlockScore 12263 poses180To240 = (-19837828 : Int) := by decide +kernel

private theorem host139Part04 : certificate.poseBlockScore 12263 poses240To300 = (32343808 : Int) := by decide +kernel

private theorem host139Part05 : certificate.poseBlockScore 12263 poses300To360 = (-19837828 : Int) := by decide +kernel

private theorem host139Part06 : certificate.poseBlockScore 12263 poses360To420 = (199762368 : Int) := by decide +kernel

private theorem host139Part07 : certificate.poseBlockScore 12263 poses420To480 = (1336596516 : Int) := by decide +kernel

private theorem host139Part08 : certificate.poseBlockScore 12263 poses480To540 = (414455056 : Int) := by decide +kernel

private theorem host139Part09 : certificate.poseBlockScore 12263 poses540To600 = (428619332 : Int) := by decide +kernel

private theorem host139Part10 : certificate.poseBlockScore 12263 poses600To660 = (232191456 : Int) := by decide +kernel

private theorem host139Part11 : certificate.poseBlockScore 12263 poses660To720 = (-48229228 : Int) := by decide +kernel

private theorem host139_le : certificate.rowScore 12263 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host139Part00, host139Part01, host139Part02, host139Part03, host139Part04, host139Part05, host139Part06, host139Part07, host139Part08, host139Part09, host139Part10, host139Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host140Part00 : certificate.poseBlockScore 22269 poses000To060 = (575723438 : Int) := by decide +kernel

private theorem host140Part01 : certificate.poseBlockScore 22269 poses060To120 = (-189331434 : Int) := by decide +kernel

private theorem host140Part02 : certificate.poseBlockScore 22269 poses120To180 = (224840736 : Int) := by decide +kernel

private theorem host140Part03 : certificate.poseBlockScore 22269 poses180To240 = (405355072 : Int) := by decide +kernel

private theorem host140Part04 : certificate.poseBlockScore 22269 poses240To300 = (-724858610 : Int) := by decide +kernel

private theorem host140Part05 : certificate.poseBlockScore 22269 poses300To360 = (83903478 : Int) := by decide +kernel

private theorem host140Part06 : certificate.poseBlockScore 22269 poses360To420 = (-280690976 : Int) := by decide +kernel

private theorem host140Part07 : certificate.poseBlockScore 22269 poses420To480 = (910886784 : Int) := by decide +kernel

private theorem host140Part08 : certificate.poseBlockScore 22269 poses480To540 = (-73674336 : Int) := by decide +kernel

private theorem host140Part09 : certificate.poseBlockScore 22269 poses540To600 = (1297552440 : Int) := by decide +kernel

private theorem host140Part10 : certificate.poseBlockScore 22269 poses600To660 = (506551056 : Int) := by decide +kernel

private theorem host140Part11 : certificate.poseBlockScore 22269 poses660To720 = (36101228 : Int) := by decide +kernel

private theorem host140_le : certificate.rowScore 22269 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host140Part00, host140Part01, host140Part02, host140Part03, host140Part04, host140Part05, host140Part06, host140Part07, host140Part08, host140Part09, host140Part10, host140Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host141Part00 : certificate.poseBlockScore 26351 poses000To060 = (-31047896 : Int) := by decide +kernel

private theorem host141Part01 : certificate.poseBlockScore 26351 poses060To120 = (496520932 : Int) := by decide +kernel

private theorem host141Part02 : certificate.poseBlockScore 26351 poses120To180 = (-31047896 : Int) := by decide +kernel

private theorem host141Part03 : certificate.poseBlockScore 26351 poses180To240 = (496520932 : Int) := by decide +kernel

private theorem host141Part04 : certificate.poseBlockScore 26351 poses240To300 = (-31047896 : Int) := by decide +kernel

private theorem host141Part05 : certificate.poseBlockScore 26351 poses300To360 = (496520932 : Int) := by decide +kernel

private theorem host141Part06 : certificate.poseBlockScore 26351 poses360To420 = (-237256952 : Int) := by decide +kernel

private theorem host141Part07 : certificate.poseBlockScore 26351 poses420To480 = (395259632 : Int) := by decide +kernel

private theorem host141Part08 : certificate.poseBlockScore 26351 poses480To540 = (7947488 : Int) := by decide +kernel

private theorem host141Part09 : certificate.poseBlockScore 26351 poses540To600 = (150055192 : Int) := by decide +kernel

private theorem host141Part10 : certificate.poseBlockScore 26351 poses600To660 = (637069504 : Int) := by decide +kernel

private theorem host141Part11 : certificate.poseBlockScore 26351 poses660To720 = (422793752 : Int) := by decide +kernel

private theorem host141_le : certificate.rowScore 26351 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host141Part00, host141Part01, host141Part02, host141Part03, host141Part04, host141Part05, host141Part06, host141Part07, host141Part08, host141Part09, host141Part10, host141Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host142Part00 : certificate.poseBlockScore 31219 poses000To060 = (349618994 : Int) := by decide +kernel

private theorem host142Part01 : certificate.poseBlockScore 31219 poses060To120 = (291011770 : Int) := by decide +kernel

private theorem host142Part02 : certificate.poseBlockScore 31219 poses120To180 = (81697480 : Int) := by decide +kernel

private theorem host142Part03 : certificate.poseBlockScore 31219 poses180To240 = (23004784 : Int) := by decide +kernel

private theorem host142Part04 : certificate.poseBlockScore 31219 poses240To300 = (349618994 : Int) := by decide +kernel

private theorem host142Part05 : certificate.poseBlockScore 31219 poses300To360 = (291011770 : Int) := by decide +kernel

private theorem host142Part06 : certificate.poseBlockScore 31219 poses360To420 = (291011770 : Int) := by decide +kernel

private theorem host142Part07 : certificate.poseBlockScore 31219 poses420To480 = (349618994 : Int) := by decide +kernel

private theorem host142Part08 : certificate.poseBlockScore 31219 poses480To540 = (320315382 : Int) := by decide +kernel

private theorem host142Part09 : certificate.poseBlockScore 31219 poses540To600 = (320315382 : Int) := by decide +kernel

private theorem host142Part10 : certificate.poseBlockScore 31219 poses600To660 = (173057054 : Int) := by decide +kernel

private theorem host142Part11 : certificate.poseBlockScore 31219 poses660To720 = (-68354790 : Int) := by decide +kernel

private theorem host142_le : certificate.rowScore 31219 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host142Part00, host142Part01, host142Part02, host142Part03, host142Part04, host142Part05, host142Part06, host142Part07, host142Part08, host142Part09, host142Part10, host142Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host143Part00 : certificate.poseBlockScore 24538 poses000To060 = (-34715406 : Int) := by decide +kernel

private theorem host143Part01 : certificate.poseBlockScore 24538 poses060To120 = (42242566 : Int) := by decide +kernel

private theorem host143Part02 : certificate.poseBlockScore 24538 poses120To180 = (-287859756 : Int) := by decide +kernel

private theorem host143Part03 : certificate.poseBlockScore 24538 poses180To240 = (127799664 : Int) := by decide +kernel

private theorem host143Part04 : certificate.poseBlockScore 24538 poses240To300 = (-422464878 : Int) := by decide +kernel

private theorem host143Part05 : certificate.poseBlockScore 24538 poses300To360 = (298228934 : Int) := by decide +kernel

private theorem host143Part06 : certificate.poseBlockScore 24538 poses360To420 = (-67324314 : Int) := by decide +kernel

private theorem host143Part07 : certificate.poseBlockScore 24538 poses420To480 = (-92735778 : Int) := by decide +kernel

private theorem host143Part08 : certificate.poseBlockScore 24538 poses480To540 = (-539816936 : Int) := by decide +kernel

private theorem host143Part09 : certificate.poseBlockScore 24538 poses540To600 = (495240372 : Int) := by decide +kernel

private theorem host143Part10 : certificate.poseBlockScore 24538 poses600To660 = (129308654 : Int) := by decide +kernel

private theorem host143Part11 : certificate.poseBlockScore 24538 poses660To720 = (-253544598 : Int) := by decide +kernel

private theorem host143_le : certificate.rowScore 24538 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host143Part00, host143Part01, host143Part02, host143Part03, host143Part04, host143Part05, host143Part06, host143Part07, host143Part08, host143Part09, host143Part10, host143Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows136To144_checked : certificate.checkRows [22390, 30963, 6127, 12263, 22269, 26351, 31219, 24538] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host136_le
  · exact host137_le
  · exact host138_le
  · exact host139_le
  · exact host140_le
  · exact host141_le
  · exact host142_le
  · exact host143_le

end Jacobson.Certificate.InducedPentagon.Numeric
