import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host064Part00 : certificate.poseBlockScore 16927 poses000To060 = (1636879272 : Int) := by decide +kernel

private theorem host064Part01 : certificate.poseBlockScore 16927 poses060To120 = (1512798864 : Int) := by decide +kernel

private theorem host064Part02 : certificate.poseBlockScore 16927 poses120To180 = (208695408 : Int) := by decide +kernel

private theorem host064Part03 : certificate.poseBlockScore 16927 poses180To240 = (-212024616 : Int) := by decide +kernel

private theorem host064Part04 : certificate.poseBlockScore 16927 poses240To300 = (156223748 : Int) := by decide +kernel

private theorem host064Part05 : certificate.poseBlockScore 16927 poses300To360 = (-249866368 : Int) := by decide +kernel

private theorem host064Part06 : certificate.poseBlockScore 16927 poses360To420 = (-107481620 : Int) := by decide +kernel

private theorem host064Part07 : certificate.poseBlockScore 16927 poses420To480 = (13839000 : Int) := by decide +kernel

private theorem host064Part08 : certificate.poseBlockScore 16927 poses480To540 = (-200615504 : Int) := by decide +kernel

private theorem host064Part09 : certificate.poseBlockScore 16927 poses540To600 = (106972884 : Int) := by decide +kernel

private theorem host064Part10 : certificate.poseBlockScore 16927 poses600To660 = (-200615504 : Int) := by decide +kernel

private theorem host064Part11 : certificate.poseBlockScore 16927 poses660To720 = (106972884 : Int) := by decide +kernel

private theorem host064_le : certificate.rowScore 16927 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host064Part00, host064Part01, host064Part02, host064Part03, host064Part04, host064Part05, host064Part06, host064Part07, host064Part08, host064Part09, host064Part10, host064Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host065Part00 : certificate.poseBlockScore 5033 poses000To060 = (-615583172 : Int) := by decide +kernel

private theorem host065Part01 : certificate.poseBlockScore 5033 poses060To120 = (-27525188 : Int) := by decide +kernel

private theorem host065Part02 : certificate.poseBlockScore 5033 poses120To180 = (373421330 : Int) := by decide +kernel

private theorem host065Part03 : certificate.poseBlockScore 5033 poses180To240 = (555969414 : Int) := by decide +kernel

private theorem host065Part04 : certificate.poseBlockScore 5033 poses240To300 = (-12779590 : Int) := by decide +kernel

private theorem host065Part05 : certificate.poseBlockScore 5033 poses300To360 = (250461742 : Int) := by decide +kernel

private theorem host065Part06 : certificate.poseBlockScore 5033 poses360To420 = (1810275556 : Int) := by decide +kernel

private theorem host065Part07 : certificate.poseBlockScore 5033 poses420To480 = (-702287388 : Int) := by decide +kernel

private theorem host065Part08 : certificate.poseBlockScore 5033 poses480To540 = (82011134 : Int) := by decide +kernel

private theorem host065Part09 : certificate.poseBlockScore 5033 poses540To600 = (77454718 : Int) := by decide +kernel

private theorem host065Part10 : certificate.poseBlockScore 5033 poses600To660 = (-539380380 : Int) := by decide +kernel

private theorem host065Part11 : certificate.poseBlockScore 5033 poses660To720 = (-335635180 : Int) := by decide +kernel

private theorem host065_le : certificate.rowScore 5033 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host065Part00, host065Part01, host065Part02, host065Part03, host065Part04, host065Part05, host065Part06, host065Part07, host065Part08, host065Part09, host065Part10, host065Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host066Part00 : certificate.poseBlockScore 8847 poses000To060 = (19557118 : Int) := by decide +kernel

private theorem host066Part01 : certificate.poseBlockScore 8847 poses060To120 = (-421326474 : Int) := by decide +kernel

private theorem host066Part02 : certificate.poseBlockScore 8847 poses120To180 = (-515243422 : Int) := by decide +kernel

private theorem host066Part03 : certificate.poseBlockScore 8847 poses180To240 = (-164902254 : Int) := by decide +kernel

private theorem host066Part04 : certificate.poseBlockScore 8847 poses240To300 = (-218012082 : Int) := by decide +kernel

private theorem host066Part05 : certificate.poseBlockScore 8847 poses300To360 = (-184114674 : Int) := by decide +kernel

private theorem host066Part06 : certificate.poseBlockScore 8847 poses360To420 = (677140480 : Int) := by decide +kernel

private theorem host066Part07 : certificate.poseBlockScore 8847 poses420To480 = (241356320 : Int) := by decide +kernel

private theorem host066Part08 : certificate.poseBlockScore 8847 poses480To540 = (-424589046 : Int) := by decide +kernel

private theorem host066Part09 : certificate.poseBlockScore 8847 poses540To600 = (-255556630 : Int) := by decide +kernel

private theorem host066Part10 : certificate.poseBlockScore 8847 poses600To660 = (152348554 : Int) := by decide +kernel

private theorem host066Part11 : certificate.poseBlockScore 8847 poses660To720 = (-60573150 : Int) := by decide +kernel

private theorem host066_le : certificate.rowScore 8847 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host066Part00, host066Part01, host066Part02, host066Part03, host066Part04, host066Part05, host066Part06, host066Part07, host066Part08, host066Part09, host066Part10, host066Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host067Part00 : certificate.poseBlockScore 5848 poses000To060 = (-924044900 : Int) := by decide +kernel

private theorem host067Part01 : certificate.poseBlockScore 5848 poses060To120 = (3562093294 : Int) := by decide +kernel

private theorem host067Part02 : certificate.poseBlockScore 5848 poses120To180 = (-174067532 : Int) := by decide +kernel

private theorem host067Part03 : certificate.poseBlockScore 5848 poses180To240 = (-64372348 : Int) := by decide +kernel

private theorem host067Part04 : certificate.poseBlockScore 5848 poses240To300 = (-174067532 : Int) := by decide +kernel

private theorem host067Part05 : certificate.poseBlockScore 5848 poses300To360 = (-64372348 : Int) := by decide +kernel

private theorem host067Part06 : certificate.poseBlockScore 5848 poses360To420 = (-670127892 : Int) := by decide +kernel

private theorem host067Part07 : certificate.poseBlockScore 5848 poses420To480 = (-297614956 : Int) := by decide +kernel

private theorem host067Part08 : certificate.poseBlockScore 5848 poses480To540 = (-1495179512 : Int) := by decide +kernel

private theorem host067Part09 : certificate.poseBlockScore 5848 poses540To600 = (3628612242 : Int) := by decide +kernel

private theorem host067Part10 : certificate.poseBlockScore 5848 poses600To660 = (343345984 : Int) := by decide +kernel

private theorem host067Part11 : certificate.poseBlockScore 5848 poses660To720 = (-897688608 : Int) := by decide +kernel

private theorem host067_le : certificate.rowScore 5848 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host067Part00, host067Part01, host067Part02, host067Part03, host067Part04, host067Part05, host067Part06, host067Part07, host067Part08, host067Part09, host067Part10, host067Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host068Part00 : certificate.poseBlockScore 23202 poses000To060 = (-885232632 : Int) := by decide +kernel

private theorem host068Part01 : certificate.poseBlockScore 23202 poses060To120 = (-191320320 : Int) := by decide +kernel

private theorem host068Part02 : certificate.poseBlockScore 23202 poses120To180 = (1272033168 : Int) := by decide +kernel

private theorem host068Part03 : certificate.poseBlockScore 23202 poses180To240 = (-198437322 : Int) := by decide +kernel

private theorem host068Part04 : certificate.poseBlockScore 23202 poses240To300 = (896934418 : Int) := by decide +kernel

private theorem host068Part05 : certificate.poseBlockScore 23202 poses300To360 = (2236453148 : Int) := by decide +kernel

private theorem host068Part06 : certificate.poseBlockScore 23202 poses360To420 = (1474110538 : Int) := by decide +kernel

private theorem host068Part07 : certificate.poseBlockScore 23202 poses420To480 = (-400514692 : Int) := by decide +kernel

private theorem host068Part08 : certificate.poseBlockScore 23202 poses480To540 = (-1629240768 : Int) := by decide +kernel

private theorem host068Part09 : certificate.poseBlockScore 23202 poses540To600 = (-875678868 : Int) := by decide +kernel

private theorem host068Part10 : certificate.poseBlockScore 23202 poses600To660 = (1676187524 : Int) := by decide +kernel

private theorem host068Part11 : certificate.poseBlockScore 23202 poses660To720 = (-602591678 : Int) := by decide +kernel

private theorem host068_le : certificate.rowScore 23202 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host068Part00, host068Part01, host068Part02, host068Part03, host068Part04, host068Part05, host068Part06, host068Part07, host068Part08, host068Part09, host068Part10, host068Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host069Part00 : certificate.poseBlockScore 4909 poses000To060 = (575058768 : Int) := by decide +kernel

private theorem host069Part01 : certificate.poseBlockScore 4909 poses060To120 = (-336607558 : Int) := by decide +kernel

private theorem host069Part02 : certificate.poseBlockScore 4909 poses120To180 = (-250793760 : Int) := by decide +kernel

private theorem host069Part03 : certificate.poseBlockScore 4909 poses180To240 = (951572888 : Int) := by decide +kernel

private theorem host069Part04 : certificate.poseBlockScore 4909 poses240To300 = (-748073512 : Int) := by decide +kernel

private theorem host069Part05 : certificate.poseBlockScore 4909 poses300To360 = (-436321450 : Int) := by decide +kernel

private theorem host069Part06 : certificate.poseBlockScore 4909 poses360To420 = (-212099960 : Int) := by decide +kernel

private theorem host069Part07 : certificate.poseBlockScore 4909 poses420To480 = (51314262 : Int) := by decide +kernel

private theorem host069Part08 : certificate.poseBlockScore 4909 poses480To540 = (-650706848 : Int) := by decide +kernel

private theorem host069Part09 : certificate.poseBlockScore 4909 poses540To600 = (655395420 : Int) := by decide +kernel

private theorem host069Part10 : certificate.poseBlockScore 4909 poses600To660 = (1392337316 : Int) := by decide +kernel

private theorem host069Part11 : certificate.poseBlockScore 4909 poses660To720 = (-140161756 : Int) := by decide +kernel

private theorem host069_le : certificate.rowScore 4909 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host069Part00, host069Part01, host069Part02, host069Part03, host069Part04, host069Part05, host069Part06, host069Part07, host069Part08, host069Part09, host069Part10, host069Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host070Part00 : certificate.poseBlockScore 1784 poses000To060 = (-871282356 : Int) := by decide +kernel

private theorem host070Part01 : certificate.poseBlockScore 1784 poses060To120 = (-418598800 : Int) := by decide +kernel

private theorem host070Part02 : certificate.poseBlockScore 1784 poses120To180 = (-218060562 : Int) := by decide +kernel

private theorem host070Part03 : certificate.poseBlockScore 1784 poses180To240 = (289127588 : Int) := by decide +kernel

private theorem host070Part04 : certificate.poseBlockScore 1784 poses240To300 = (-218060562 : Int) := by decide +kernel

private theorem host070Part05 : certificate.poseBlockScore 1784 poses300To360 = (289127588 : Int) := by decide +kernel

private theorem host070Part06 : certificate.poseBlockScore 1784 poses360To420 = (463078184 : Int) := by decide +kernel

private theorem host070Part07 : certificate.poseBlockScore 1784 poses420To480 = (495983584 : Int) := by decide +kernel

private theorem host070Part08 : certificate.poseBlockScore 1784 poses480To540 = (164806980 : Int) := by decide +kernel

private theorem host070Part09 : certificate.poseBlockScore 1784 poses540To600 = (-666354972 : Int) := by decide +kernel

private theorem host070Part10 : certificate.poseBlockScore 1784 poses600To660 = (286148524 : Int) := by decide +kernel

private theorem host070Part11 : certificate.poseBlockScore 1784 poses660To720 = (-733866808 : Int) := by decide +kernel

private theorem host070_le : certificate.rowScore 1784 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host070Part00, host070Part01, host070Part02, host070Part03, host070Part04, host070Part05, host070Part06, host070Part07, host070Part08, host070Part09, host070Part10, host070Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host071Part00 : certificate.poseBlockScore 4907 poses000To060 = (-107230004 : Int) := by decide +kernel

private theorem host071Part01 : certificate.poseBlockScore 4907 poses060To120 = (-74132448 : Int) := by decide +kernel

private theorem host071Part02 : certificate.poseBlockScore 4907 poses120To180 = (-1403179244 : Int) := by decide +kernel

private theorem host071Part03 : certificate.poseBlockScore 4907 poses180To240 = (74274504 : Int) := by decide +kernel

private theorem host071Part04 : certificate.poseBlockScore 4907 poses240To300 = (-250060798 : Int) := by decide +kernel

private theorem host071Part05 : certificate.poseBlockScore 4907 poses300To360 = (68698346 : Int) := by decide +kernel

private theorem host071Part06 : certificate.poseBlockScore 4907 poses360To420 = (-711070148 : Int) := by decide +kernel

private theorem host071Part07 : certificate.poseBlockScore 4907 poses420To480 = (613175782 : Int) := by decide +kernel

private theorem host071Part08 : certificate.poseBlockScore 4907 poses480To540 = (-474600076 : Int) := by decide +kernel

private theorem host071Part09 : certificate.poseBlockScore 4907 poses540To600 = (376705710 : Int) := by decide +kernel

private theorem host071Part10 : certificate.poseBlockScore 4907 poses600To660 = (1314912384 : Int) := by decide +kernel

private theorem host071Part11 : certificate.poseBlockScore 4907 poses660To720 = (-96820936 : Int) := by decide +kernel

private theorem host071_le : certificate.rowScore 4907 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host071Part00, host071Part01, host071Part02, host071Part03, host071Part04, host071Part05, host071Part06, host071Part07, host071Part08, host071Part09, host071Part10, host071Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows064To072_checked : certificate.checkRows [16927, 5033, 8847, 5848, 23202, 4909, 1784, 4907] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host064_le
  · exact host065_le
  · exact host066_le
  · exact host067_le
  · exact host068_le
  · exact host069_le
  · exact host070_le
  · exact host071_le

end Jacobson.Certificate.InducedPentagon.Numeric
