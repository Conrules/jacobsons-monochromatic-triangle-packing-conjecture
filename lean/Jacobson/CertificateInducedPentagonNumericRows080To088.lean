import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host080Part00 : certificate.poseBlockScore 639 poses000To060 = (2240054212 : Int) := by decide +kernel

private theorem host080Part01 : certificate.poseBlockScore 639 poses060To120 = (1224597596 : Int) := by decide +kernel

private theorem host080Part02 : certificate.poseBlockScore 639 poses120To180 = (290821228 : Int) := by decide +kernel

private theorem host080Part03 : certificate.poseBlockScore 639 poses180To240 = (-301758944 : Int) := by decide +kernel

private theorem host080Part04 : certificate.poseBlockScore 639 poses240To300 = (290821228 : Int) := by decide +kernel

private theorem host080Part05 : certificate.poseBlockScore 639 poses300To360 = (-301758944 : Int) := by decide +kernel

private theorem host080Part06 : certificate.poseBlockScore 639 poses360To420 = (198495396 : Int) := by decide +kernel

private theorem host080Part07 : certificate.poseBlockScore 639 poses420To480 = (-209433112 : Int) := by decide +kernel

private theorem host080Part08 : certificate.poseBlockScore 639 poses480To540 = (-449600732 : Int) := by decide +kernel

private theorem host080Part09 : certificate.poseBlockScore 639 poses540To600 = (119739320 : Int) := by decide +kernel

private theorem host080Part10 : certificate.poseBlockScore 639 poses600To660 = (-449600732 : Int) := by decide +kernel

private theorem host080Part11 : certificate.poseBlockScore 639 poses660To720 = (119739320 : Int) := by decide +kernel

private theorem host080_le : certificate.rowScore 639 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host080Part00, host080Part01, host080Part02, host080Part03, host080Part04, host080Part05, host080Part06, host080Part07, host080Part08, host080Part09, host080Part10, host080Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host081Part00 : certificate.poseBlockScore 8815 poses000To060 = (302329860 : Int) := by decide +kernel

private theorem host081Part01 : certificate.poseBlockScore 8815 poses060To120 = (-66748740 : Int) := by decide +kernel

private theorem host081Part02 : certificate.poseBlockScore 8815 poses120To180 = (86191808 : Int) := by decide +kernel

private theorem host081Part03 : certificate.poseBlockScore 8815 poses180To240 = (-459064072 : Int) := by decide +kernel

private theorem host081Part04 : certificate.poseBlockScore 8815 poses240To300 = (86191808 : Int) := by decide +kernel

private theorem host081Part05 : certificate.poseBlockScore 8815 poses300To360 = (-459064072 : Int) := by decide +kernel

private theorem host081Part06 : certificate.poseBlockScore 8815 poses360To420 = (302329860 : Int) := by decide +kernel

private theorem host081Part07 : certificate.poseBlockScore 8815 poses420To480 = (-66748740 : Int) := by decide +kernel

private theorem host081Part08 : certificate.poseBlockScore 8815 poses480To540 = (-513439936 : Int) := by decide +kernel

private theorem host081Part09 : certificate.poseBlockScore 8815 poses540To600 = (-163634136 : Int) := by decide +kernel

private theorem host081Part10 : certificate.poseBlockScore 8815 poses600To660 = (-505958800 : Int) := by decide +kernel

private theorem host081Part11 : certificate.poseBlockScore 8815 poses660To720 = (-171115272 : Int) := by decide +kernel

private theorem host081_le : certificate.rowScore 8815 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host081Part00, host081Part01, host081Part02, host081Part03, host081Part04, host081Part05, host081Part06, host081Part07, host081Part08, host081Part09, host081Part10, host081Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host082Part00 : certificate.poseBlockScore 3811 poses000To060 = (105787072 : Int) := by decide +kernel

private theorem host082Part01 : certificate.poseBlockScore 3811 poses060To120 = (11651308 : Int) := by decide +kernel

private theorem host082Part02 : certificate.poseBlockScore 3811 poses120To180 = (-364956768 : Int) := by decide +kernel

private theorem host082Part03 : certificate.poseBlockScore 3811 poses180To240 = (-698080224 : Int) := by decide +kernel

private theorem host082Part04 : certificate.poseBlockScore 3811 poses240To300 = (2453842638 : Int) := by decide +kernel

private theorem host082Part05 : certificate.poseBlockScore 3811 poses300To360 = (1408323054 : Int) := by decide +kernel

private theorem host082Part06 : certificate.poseBlockScore 3811 poses360To420 = (105787072 : Int) := by decide +kernel

private theorem host082Part07 : certificate.poseBlockScore 3811 poses420To480 = (11651308 : Int) := by decide +kernel

private theorem host082Part08 : certificate.poseBlockScore 3811 poses480To540 = (105787072 : Int) := by decide +kernel

private theorem host082Part09 : certificate.poseBlockScore 3811 poses540To600 = (11651308 : Int) := by decide +kernel

private theorem host082Part10 : certificate.poseBlockScore 3811 poses600To660 = (52748888 : Int) := by decide +kernel

private theorem host082Part11 : certificate.poseBlockScore 3811 poses660To720 = (-431760788 : Int) := by decide +kernel

private theorem host082_le : certificate.rowScore 3811 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host082Part00, host082Part01, host082Part02, host082Part03, host082Part04, host082Part05, host082Part06, host082Part07, host082Part08, host082Part09, host082Part10, host082Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host083Part00 : certificate.poseBlockScore 5097 poses000To060 = (302990678 : Int) := by decide +kernel

private theorem host083Part01 : certificate.poseBlockScore 5097 poses060To120 = (232914190 : Int) := by decide +kernel

private theorem host083Part02 : certificate.poseBlockScore 5097 poses120To180 = (1294702540 : Int) := by decide +kernel

private theorem host083Part03 : certificate.poseBlockScore 5097 poses180To240 = (1831654216 : Int) := by decide +kernel

private theorem host083Part04 : certificate.poseBlockScore 5097 poses240To300 = (287752614 : Int) := by decide +kernel

private theorem host083Part05 : certificate.poseBlockScore 5097 poses300To360 = (248152254 : Int) := by decide +kernel

private theorem host083Part06 : certificate.poseBlockScore 5097 poses360To420 = (544105520 : Int) := by decide +kernel

private theorem host083Part07 : certificate.poseBlockScore 5097 poses420To480 = (-1112376928 : Int) := by decide +kernel

private theorem host083Part08 : certificate.poseBlockScore 5097 poses480To540 = (-539651256 : Int) := by decide +kernel

private theorem host083Part09 : certificate.poseBlockScore 5097 poses540To600 = (-28620152 : Int) := by decide +kernel

private theorem host083Part10 : certificate.poseBlockScore 5097 poses600To660 = (108792170 : Int) := by decide +kernel

private theorem host083Part11 : certificate.poseBlockScore 5097 poses660To720 = (-398438806 : Int) := by decide +kernel

private theorem host083_le : certificate.rowScore 5097 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host083Part00, host083Part01, host083Part02, host083Part03, host083Part04, host083Part05, host083Part06, host083Part07, host083Part08, host083Part09, host083Part10, host083Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host084Part00 : certificate.poseBlockScore 21225 poses000To060 = (-134983870 : Int) := by decide +kernel

private theorem host084Part01 : certificate.poseBlockScore 21225 poses060To120 = (-327839950 : Int) := by decide +kernel

private theorem host084Part02 : certificate.poseBlockScore 21225 poses120To180 = (-863370244 : Int) := by decide +kernel

private theorem host084Part03 : certificate.poseBlockScore 21225 poses180To240 = (-391716382 : Int) := by decide +kernel

private theorem host084Part04 : certificate.poseBlockScore 21225 poses240To300 = (-231083030 : Int) := by decide +kernel

private theorem host084Part05 : certificate.poseBlockScore 21225 poses300To360 = (1820993904 : Int) := by decide +kernel

private theorem host084Part06 : certificate.poseBlockScore 21225 poses360To420 = (203826138 : Int) := by decide +kernel

private theorem host084Part07 : certificate.poseBlockScore 21225 poses420To480 = (-741555204 : Int) := by decide +kernel

private theorem host084Part08 : certificate.poseBlockScore 21225 poses480To540 = (864573180 : Int) := by decide +kernel

private theorem host084Part09 : certificate.poseBlockScore 21225 poses540To600 = (-766993062 : Int) := by decide +kernel

private theorem host084Part10 : certificate.poseBlockScore 21225 poses600To660 = (-298727246 : Int) := by decide +kernel

private theorem host084Part11 : certificate.poseBlockScore 21225 poses660To720 = (-656150598 : Int) := by decide +kernel

private theorem host084_le : certificate.rowScore 21225 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host084Part00, host084Part01, host084Part02, host084Part03, host084Part04, host084Part05, host084Part06, host084Part07, host084Part08, host084Part09, host084Part10, host084Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host085Part00 : certificate.poseBlockScore 2923 poses000To060 = (-226683328 : Int) := by decide +kernel

private theorem host085Part01 : certificate.poseBlockScore 2923 poses060To120 = (3441612064 : Int) := by decide +kernel

private theorem host085Part02 : certificate.poseBlockScore 2923 poses120To180 = (-629368602 : Int) := by decide +kernel

private theorem host085Part03 : certificate.poseBlockScore 2923 poses180To240 = (-822308958 : Int) := by decide +kernel

private theorem host085Part04 : certificate.poseBlockScore 2923 poses240To300 = (-629368602 : Int) := by decide +kernel

private theorem host085Part05 : certificate.poseBlockScore 2923 poses300To360 = (-822308958 : Int) := by decide +kernel

private theorem host085Part06 : certificate.poseBlockScore 2923 poses360To420 = (-370816400 : Int) := by decide +kernel

private theorem host085Part07 : certificate.poseBlockScore 2923 poses420To480 = (402054032 : Int) := by decide +kernel

private theorem host085Part08 : certificate.poseBlockScore 2923 poses480To540 = (-690924004 : Int) := by decide +kernel

private theorem host085Part09 : certificate.poseBlockScore 2923 poses540To600 = (3089698804 : Int) := by decide +kernel

private theorem host085Part10 : certificate.poseBlockScore 2923 poses600To660 = (-500671648 : Int) := by decide +kernel

private theorem host085Part11 : certificate.poseBlockScore 2923 poses660To720 = (531909280 : Int) := by decide +kernel

private theorem host085_le : certificate.rowScore 2923 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host085Part00, host085Part01, host085Part02, host085Part03, host085Part04, host085Part05, host085Part06, host085Part07, host085Part08, host085Part09, host085Part10, host085Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host086Part00 : certificate.poseBlockScore 4857 poses000To060 = (-627632464 : Int) := by decide +kernel

private theorem host086Part01 : certificate.poseBlockScore 4857 poses060To120 = (1356368876 : Int) := by decide +kernel

private theorem host086Part02 : certificate.poseBlockScore 4857 poses120To180 = (-192641570 : Int) := by decide +kernel

private theorem host086Part03 : certificate.poseBlockScore 4857 poses180To240 = (-347307214 : Int) := by decide +kernel

private theorem host086Part04 : certificate.poseBlockScore 4857 poses240To300 = (-765891744 : Int) := by decide +kernel

private theorem host086Part05 : certificate.poseBlockScore 4857 poses300To360 = (561660200 : Int) := by decide +kernel

private theorem host086Part06 : certificate.poseBlockScore 4857 poses360To420 = (227423404 : Int) := by decide +kernel

private theorem host086Part07 : certificate.poseBlockScore 4857 poses420To480 = (109047598 : Int) := by decide +kernel

private theorem host086Part08 : certificate.poseBlockScore 4857 poses480To540 = (28304560 : Int) := by decide +kernel

private theorem host086Part09 : certificate.poseBlockScore 4857 poses540To600 = (-626587246 : Int) := by decide +kernel

private theorem host086Part10 : certificate.poseBlockScore 4857 poses600To660 = (-142761288 : Int) := by decide +kernel

private theorem host086Part11 : certificate.poseBlockScore 4857 poses660To720 = (1336394936 : Int) := by decide +kernel

private theorem host086_le : certificate.rowScore 4857 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host086Part00, host086Part01, host086Part02, host086Part03, host086Part04, host086Part05, host086Part06, host086Part07, host086Part08, host086Part09, host086Part10, host086Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host087Part00 : certificate.poseBlockScore 2895 poses000To060 = (571102700 : Int) := by decide +kernel

private theorem host087Part01 : certificate.poseBlockScore 2895 poses060To120 = (488028124 : Int) := by decide +kernel

private theorem host087Part02 : certificate.poseBlockScore 2895 poses120To180 = (-148266280 : Int) := by decide +kernel

private theorem host087Part03 : certificate.poseBlockScore 2895 poses180To240 = (-452077388 : Int) := by decide +kernel

private theorem host087Part04 : certificate.poseBlockScore 2895 poses240To300 = (-148266280 : Int) := by decide +kernel

private theorem host087Part05 : certificate.poseBlockScore 2895 poses300To360 = (-452077388 : Int) := by decide +kernel

private theorem host087Part06 : certificate.poseBlockScore 2895 poses360To420 = (-264339376 : Int) := by decide +kernel

private theorem host087Part07 : certificate.poseBlockScore 2895 poses420To480 = (-48527708 : Int) := by decide +kernel

private theorem host087Part08 : certificate.poseBlockScore 2895 poses480To540 = (-658889408 : Int) := by decide +kernel

private theorem host087Part09 : certificate.poseBlockScore 2895 poses540To600 = (-307177504 : Int) := by decide +kernel

private theorem host087Part10 : certificate.poseBlockScore 2895 poses600To660 = (-335120064 : Int) := by decide +kernel

private theorem host087Part11 : certificate.poseBlockScore 2895 poses660To720 = (601653724 : Int) := by decide +kernel

private theorem host087_le : certificate.rowScore 2895 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host087Part00, host087Part01, host087Part02, host087Part03, host087Part04, host087Part05, host087Part06, host087Part07, host087Part08, host087Part09, host087Part10, host087Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows080To088_checked : certificate.checkRows [639, 8815, 3811, 5097, 21225, 2923, 4857, 2895] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host080_le
  · exact host081_le
  · exact host082_le
  · exact host083_le
  · exact host084_le
  · exact host085_le
  · exact host086_le
  · exact host087_le

end Jacobson.Certificate.InducedPentagon.Numeric
