import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host048Part00 : certificate.poseBlockScore 24636 poses000To060 = (290812088 : Int) := by decide +kernel

private theorem host048Part01 : certificate.poseBlockScore 24636 poses060To120 = (-253897856 : Int) := by decide +kernel

private theorem host048Part02 : certificate.poseBlockScore 24636 poses120To180 = (499668874 : Int) := by decide +kernel

private theorem host048Part03 : certificate.poseBlockScore 24636 poses180To240 = (325026442 : Int) := by decide +kernel

private theorem host048Part04 : certificate.poseBlockScore 24636 poses240To300 = (499668874 : Int) := by decide +kernel

private theorem host048Part05 : certificate.poseBlockScore 24636 poses300To360 = (325026442 : Int) := by decide +kernel

private theorem host048Part06 : certificate.poseBlockScore 24636 poses360To420 = (349645068 : Int) := by decide +kernel

private theorem host048Part07 : certificate.poseBlockScore 24636 poses420To480 = (174722860 : Int) := by decide +kernel

private theorem host048Part08 : certificate.poseBlockScore 24636 poses480To540 = (348518076 : Int) := by decide +kernel

private theorem host048Part09 : certificate.poseBlockScore 24636 poses540To600 = (175849852 : Int) := by decide +kernel

private theorem host048Part10 : certificate.poseBlockScore 24636 poses600To660 = (290812088 : Int) := by decide +kernel

private theorem host048Part11 : certificate.poseBlockScore 24636 poses660To720 = (-253897856 : Int) := by decide +kernel

private theorem host048_le : certificate.rowScore 24636 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host048Part00, host048Part01, host048Part02, host048Part03, host048Part04, host048Part05, host048Part06, host048Part07, host048Part08, host048Part09, host048Part10, host048Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host049Part00 : certificate.poseBlockScore 4728 poses000To060 = (-93996616 : Int) := by decide +kernel

private theorem host049Part01 : certificate.poseBlockScore 4728 poses060To120 = (75234982 : Int) := by decide +kernel

private theorem host049Part02 : certificate.poseBlockScore 4728 poses120To180 = (-58721514 : Int) := by decide +kernel

private theorem host049Part03 : certificate.poseBlockScore 4728 poses180To240 = (98269178 : Int) := by decide +kernel

private theorem host049Part04 : certificate.poseBlockScore 4728 poses240To300 = (-58721514 : Int) := by decide +kernel

private theorem host049Part05 : certificate.poseBlockScore 4728 poses300To360 = (98269178 : Int) := by decide +kernel

private theorem host049Part06 : certificate.poseBlockScore 4728 poses360To420 = (836290652 : Int) := by decide +kernel

private theorem host049Part07 : certificate.poseBlockScore 4728 poses420To480 = (-432178676 : Int) := by decide +kernel

private theorem host049Part08 : certificate.poseBlockScore 4728 poses480To540 = (-876527820 : Int) := by decide +kernel

private theorem host049Part09 : certificate.poseBlockScore 4728 poses540To600 = (174272398 : Int) := by decide +kernel

private theorem host049Part10 : certificate.poseBlockScore 4728 poses600To660 = (367780076 : Int) := by decide +kernel

private theorem host049Part11 : certificate.poseBlockScore 4728 poses660To720 = (-545734820 : Int) := by decide +kernel

private theorem host049_le : certificate.rowScore 4728 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host049Part00, host049Part01, host049Part02, host049Part03, host049Part04, host049Part05, host049Part06, host049Part07, host049Part08, host049Part09, host049Part10, host049Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host050Part00 : certificate.poseBlockScore 1752 poses000To060 = (-892549700 : Int) := by decide +kernel

private theorem host050Part01 : certificate.poseBlockScore 1752 poses060To120 = (-411356532 : Int) := by decide +kernel

private theorem host050Part02 : certificate.poseBlockScore 1752 poses120To180 = (-212469832 : Int) := by decide +kernel

private theorem host050Part03 : certificate.poseBlockScore 1752 poses180To240 = (417732254 : Int) := by decide +kernel

private theorem host050Part04 : certificate.poseBlockScore 1752 poses240To300 = (-212469832 : Int) := by decide +kernel

private theorem host050Part05 : certificate.poseBlockScore 1752 poses300To360 = (417732254 : Int) := by decide +kernel

private theorem host050Part06 : certificate.poseBlockScore 1752 poses360To420 = (182343028 : Int) := by decide +kernel

private theorem host050Part07 : certificate.poseBlockScore 1752 poses420To480 = (500617044 : Int) := by decide +kernel

private theorem host050Part08 : certificate.poseBlockScore 1752 poses480To540 = (-2686456 : Int) := by decide +kernel

private theorem host050Part09 : certificate.poseBlockScore 1752 poses540To600 = (-799615184 : Int) := by decide +kernel

private theorem host050Part10 : certificate.poseBlockScore 1752 poses600To660 = (327015856 : Int) := by decide +kernel

private theorem host050Part11 : certificate.poseBlockScore 1752 poses660To720 = (-698326280 : Int) := by decide +kernel

private theorem host050_le : certificate.rowScore 1752 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host050Part00, host050Part01, host050Part02, host050Part03, host050Part04, host050Part05, host050Part06, host050Part07, host050Part08, host050Part09, host050Part10, host050Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host051Part00 : certificate.poseBlockScore 4905 poses000To060 = (-227446638 : Int) := by decide +kernel

private theorem host051Part01 : certificate.poseBlockScore 4905 poses060To120 = (301958768 : Int) := by decide +kernel

private theorem host051Part02 : certificate.poseBlockScore 4905 poses120To180 = (-1758248204 : Int) := by decide +kernel

private theorem host051Part03 : certificate.poseBlockScore 4905 poses180To240 = (734795784 : Int) := by decide +kernel

private theorem host051Part04 : certificate.poseBlockScore 4905 poses240To300 = (135119516 : Int) := by decide +kernel

private theorem host051Part05 : certificate.poseBlockScore 4905 poses300To360 = (-60607386 : Int) := by decide +kernel

private theorem host051Part06 : certificate.poseBlockScore 4905 poses360To420 = (230568242 : Int) := by decide +kernel

private theorem host051Part07 : certificate.poseBlockScore 4905 poses420To480 = (749794226 : Int) := by decide +kernel

private theorem host051Part08 : certificate.poseBlockScore 4905 poses480To540 = (361108860 : Int) := by decide +kernel

private theorem host051Part09 : certificate.poseBlockScore 4905 poses540To600 = (619253608 : Int) := by decide +kernel

private theorem host051Part10 : certificate.poseBlockScore 4905 poses600To660 = (1382738404 : Int) := by decide +kernel

private theorem host051Part11 : certificate.poseBlockScore 4905 poses660To720 = (-63609044 : Int) := by decide +kernel

private theorem host051_le : certificate.rowScore 4905 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host051Part00, host051Part01, host051Part02, host051Part03, host051Part04, host051Part05, host051Part06, host051Part07, host051Part08, host051Part09, host051Part10, host051Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host052Part00 : certificate.poseBlockScore 21041 poses000To060 = (68638874 : Int) := by decide +kernel

private theorem host052Part01 : certificate.poseBlockScore 21041 poses060To120 = (68638874 : Int) := by decide +kernel

private theorem host052Part02 : certificate.poseBlockScore 21041 poses120To180 = (54263068 : Int) := by decide +kernel

private theorem host052Part03 : certificate.poseBlockScore 21041 poses180To240 = (83014680 : Int) := by decide +kernel

private theorem host052Part04 : certificate.poseBlockScore 21041 poses240To300 = (-392040696 : Int) := by decide +kernel

private theorem host052Part05 : certificate.poseBlockScore 21041 poses300To360 = (529318444 : Int) := by decide +kernel

private theorem host052Part06 : certificate.poseBlockScore 21041 poses360To420 = (68638874 : Int) := by decide +kernel

private theorem host052Part07 : certificate.poseBlockScore 21041 poses420To480 = (68638874 : Int) := by decide +kernel

private theorem host052Part08 : certificate.poseBlockScore 21041 poses480To540 = (529318444 : Int) := by decide +kernel

private theorem host052Part09 : certificate.poseBlockScore 21041 poses540To600 = (-392040696 : Int) := by decide +kernel

private theorem host052Part10 : certificate.poseBlockScore 21041 poses600To660 = (83014680 : Int) := by decide +kernel

private theorem host052Part11 : certificate.poseBlockScore 21041 poses660To720 = (54263068 : Int) := by decide +kernel

private theorem host052_le : certificate.rowScore 21041 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host052Part00, host052Part01, host052Part02, host052Part03, host052Part04, host052Part05, host052Part06, host052Part07, host052Part08, host052Part09, host052Part10, host052Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host053Part00 : certificate.poseBlockScore 17016 poses000To060 = (425338172 : Int) := by decide +kernel

private theorem host053Part01 : certificate.poseBlockScore 17016 poses060To120 = (36618256 : Int) := by decide +kernel

private theorem host053Part02 : certificate.poseBlockScore 17016 poses120To180 = (203364068 : Int) := by decide +kernel

private theorem host053Part03 : certificate.poseBlockScore 17016 poses180To240 = (258592360 : Int) := by decide +kernel

private theorem host053Part04 : certificate.poseBlockScore 17016 poses240To300 = (203364068 : Int) := by decide +kernel

private theorem host053Part05 : certificate.poseBlockScore 17016 poses300To360 = (258592360 : Int) := by decide +kernel

private theorem host053Part06 : certificate.poseBlockScore 17016 poses360To420 = (36618256 : Int) := by decide +kernel

private theorem host053Part07 : certificate.poseBlockScore 17016 poses420To480 = (425338172 : Int) := by decide +kernel

private theorem host053Part08 : certificate.poseBlockScore 17016 poses480To540 = (425338172 : Int) := by decide +kernel

private theorem host053Part09 : certificate.poseBlockScore 17016 poses540To600 = (36618256 : Int) := by decide +kernel

private theorem host053Part10 : certificate.poseBlockScore 17016 poses600To660 = (425338172 : Int) := by decide +kernel

private theorem host053Part11 : certificate.poseBlockScore 17016 poses660To720 = (36618256 : Int) := by decide +kernel

private theorem host053_le : certificate.rowScore 17016 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host053Part00, host053Part01, host053Part02, host053Part03, host053Part04, host053Part05, host053Part06, host053Part07, host053Part08, host053Part09, host053Part10, host053Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host054Part00 : certificate.poseBlockScore 631 poses000To060 = (302071420 : Int) := by decide +kernel

private theorem host054Part01 : certificate.poseBlockScore 631 poses060To120 = (1553674880 : Int) := by decide +kernel

private theorem host054Part02 : certificate.poseBlockScore 631 poses120To180 = (9363440 : Int) := by decide +kernel

private theorem host054Part03 : certificate.poseBlockScore 631 poses180To240 = (111674232 : Int) := by decide +kernel

private theorem host054Part04 : certificate.poseBlockScore 631 poses240To300 = (9363440 : Int) := by decide +kernel

private theorem host054Part05 : certificate.poseBlockScore 631 poses300To360 = (111674232 : Int) := by decide +kernel

private theorem host054Part06 : certificate.poseBlockScore 631 poses360To420 = (163054836 : Int) := by decide +kernel

private theorem host054Part07 : certificate.poseBlockScore 631 poses420To480 = (-42017164 : Int) := by decide +kernel

private theorem host054Part08 : certificate.poseBlockScore 631 poses480To540 = (557346652 : Int) := by decide +kernel

private theorem host054Part09 : certificate.poseBlockScore 631 poses540To600 = (566032616 : Int) := by decide +kernel

private theorem host054Part10 : certificate.poseBlockScore 631 poses600To660 = (-446508700 : Int) := by decide +kernel

private theorem host054Part11 : certificate.poseBlockScore 631 poses660To720 = (-123297944 : Int) := by decide +kernel

private theorem host054_le : certificate.rowScore 631 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host054Part00, host054Part01, host054Part02, host054Part03, host054Part04, host054Part05, host054Part06, host054Part07, host054Part08, host054Part09, host054Part10, host054Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host055Part00 : certificate.poseBlockScore 1763 poses000To060 = (-240906028 : Int) := by decide +kernel

private theorem host055Part01 : certificate.poseBlockScore 1763 poses060To120 = (467379172 : Int) := by decide +kernel

private theorem host055Part02 : certificate.poseBlockScore 1763 poses120To180 = (-362840 : Int) := by decide +kernel

private theorem host055Part03 : certificate.poseBlockScore 1763 poses180To240 = (281131988 : Int) := by decide +kernel

private theorem host055Part04 : certificate.poseBlockScore 1763 poses240To300 = (-362840 : Int) := by decide +kernel

private theorem host055Part05 : certificate.poseBlockScore 1763 poses300To360 = (281131988 : Int) := by decide +kernel

private theorem host055Part06 : certificate.poseBlockScore 1763 poses360To420 = (-240906028 : Int) := by decide +kernel

private theorem host055Part07 : certificate.poseBlockScore 1763 poses420To480 = (467379172 : Int) := by decide +kernel

private theorem host055Part08 : certificate.poseBlockScore 1763 poses480To540 = (-240906028 : Int) := by decide +kernel

private theorem host055Part09 : certificate.poseBlockScore 1763 poses540To600 = (467379172 : Int) := by decide +kernel

private theorem host055Part10 : certificate.poseBlockScore 1763 poses600To660 = (777906948 : Int) := by decide +kernel

private theorem host055Part11 : certificate.poseBlockScore 1763 poses660To720 = (753237996 : Int) := by decide +kernel

private theorem host055_le : certificate.rowScore 1763 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host055Part00, host055Part01, host055Part02, host055Part03, host055Part04, host055Part05, host055Part06, host055Part07, host055Part08, host055Part09, host055Part10, host055Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows048To056_checked : certificate.checkRows [24636, 4728, 1752, 4905, 21041, 17016, 631, 1763] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host048_le
  · exact host049_le
  · exact host050_le
  · exact host051_le
  · exact host052_le
  · exact host053_le
  · exact host054_le
  · exact host055_le

end Jacobson.Certificate.InducedPentagon.Numeric
