import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host128Part00 : certificate.poseBlockScore 22142 poses000To060 = (-341769840 : Int) := by decide +kernel

private theorem host128Part01 : certificate.poseBlockScore 22142 poses060To120 = (-141573756 : Int) := by decide +kernel

private theorem host128Part02 : certificate.poseBlockScore 22142 poses120To180 = (44433904 : Int) := by decide +kernel

private theorem host128Part03 : certificate.poseBlockScore 22142 poses180To240 = (2308712172 : Int) := by decide +kernel

private theorem host128Part04 : certificate.poseBlockScore 22142 poses240To300 = (-492048638 : Int) := by decide +kernel

private theorem host128Part05 : certificate.poseBlockScore 22142 poses300To360 = (8705042 : Int) := by decide +kernel

private theorem host128Part06 : certificate.poseBlockScore 22142 poses360To420 = (-141573756 : Int) := by decide +kernel

private theorem host128Part07 : certificate.poseBlockScore 22142 poses420To480 = (-341769840 : Int) := by decide +kernel

private theorem host128Part08 : certificate.poseBlockScore 22142 poses480To540 = (-341769840 : Int) := by decide +kernel

private theorem host128Part09 : certificate.poseBlockScore 22142 poses540To600 = (-141573756 : Int) := by decide +kernel

private theorem host128Part10 : certificate.poseBlockScore 22142 poses600To660 = (2649660876 : Int) := by decide +kernel

private theorem host128Part11 : certificate.poseBlockScore 22142 poses660To720 = (-296514800 : Int) := by decide +kernel

private theorem host128_le : certificate.rowScore 22142 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host128Part00, host128Part01, host128Part02, host128Part03, host128Part04, host128Part05, host128Part06, host128Part07, host128Part08, host128Part09, host128Part10, host128Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host129Part00 : certificate.poseBlockScore 24182 poses000To060 = (845125132 : Int) := by decide +kernel

private theorem host129Part01 : certificate.poseBlockScore 24182 poses060To120 = (-285130768 : Int) := by decide +kernel

private theorem host129Part02 : certificate.poseBlockScore 24182 poses120To180 = (310188368 : Int) := by decide +kernel

private theorem host129Part03 : certificate.poseBlockScore 24182 poses180To240 = (154806152 : Int) := by decide +kernel

private theorem host129Part04 : certificate.poseBlockScore 24182 poses240To300 = (1086118058 : Int) := by decide +kernel

private theorem host129Part05 : certificate.poseBlockScore 24182 poses300To360 = (18718902 : Int) := by decide +kernel

private theorem host129Part06 : certificate.poseBlockScore 24182 poses360To420 = (-203010534 : Int) := by decide +kernel

private theorem host129Part07 : certificate.poseBlockScore 24182 poses420To480 = (525076558 : Int) := by decide +kernel

private theorem host129Part08 : certificate.poseBlockScore 24182 poses480To540 = (845125132 : Int) := by decide +kernel

private theorem host129Part09 : certificate.poseBlockScore 24182 poses540To600 = (-285130768 : Int) := by decide +kernel

private theorem host129Part10 : certificate.poseBlockScore 24182 poses600To660 = (-3756944 : Int) := by decide +kernel

private theorem host129Part11 : certificate.poseBlockScore 24182 poses660To720 = (-235844596 : Int) := by decide +kernel

private theorem host129_le : certificate.rowScore 24182 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host129Part00, host129Part01, host129Part02, host129Part03, host129Part04, host129Part05, host129Part06, host129Part07, host129Part08, host129Part09, host129Part10, host129Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host130Part00 : certificate.poseBlockScore 21497 poses000To060 = (256724746 : Int) := by decide +kernel

private theorem host130Part01 : certificate.poseBlockScore 21497 poses060To120 = (-7667914 : Int) := by decide +kernel

private theorem host130Part02 : certificate.poseBlockScore 21497 poses120To180 = (764308892 : Int) := by decide +kernel

private theorem host130Part03 : certificate.poseBlockScore 21497 poses180To240 = (658924672 : Int) := by decide +kernel

private theorem host130Part04 : certificate.poseBlockScore 21497 poses240To300 = (347682460 : Int) := by decide +kernel

private theorem host130Part05 : certificate.poseBlockScore 21497 poses300To360 = (453563656 : Int) := by decide +kernel

private theorem host130Part06 : certificate.poseBlockScore 21497 poses360To420 = (1318735540 : Int) := by decide +kernel

private theorem host130Part07 : certificate.poseBlockScore 21497 poses420To480 = (-473620328 : Int) := by decide +kernel

private theorem host130Part08 : certificate.poseBlockScore 21497 poses480To540 = (-284686172 : Int) := by decide +kernel

private theorem host130Part09 : certificate.poseBlockScore 21497 poses540To600 = (-510426608 : Int) := by decide +kernel

private theorem host130Part10 : certificate.poseBlockScore 21497 poses600To660 = (256724746 : Int) := by decide +kernel

private theorem host130Part11 : certificate.poseBlockScore 21497 poses660To720 = (-7667914 : Int) := by decide +kernel

private theorem host130_le : certificate.rowScore 21497 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host130Part00, host130Part01, host130Part02, host130Part03, host130Part04, host130Part05, host130Part06, host130Part07, host130Part08, host130Part09, host130Part10, host130Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host131Part00 : certificate.poseBlockScore 15165 poses000To060 = (114712810 : Int) := by decide +kernel

private theorem host131Part01 : certificate.poseBlockScore 15165 poses060To120 = (453311070 : Int) := by decide +kernel

private theorem host131Part02 : certificate.poseBlockScore 15165 poses120To180 = (21214230 : Int) := by decide +kernel

private theorem host131Part03 : certificate.poseBlockScore 15165 poses180To240 = (-907064020 : Int) := by decide +kernel

private theorem host131Part04 : certificate.poseBlockScore 15165 poses240To300 = (-551468108 : Int) := by decide +kernel

private theorem host131Part05 : certificate.poseBlockScore 15165 poses300To360 = (-334381682 : Int) := by decide +kernel

private theorem host131Part06 : certificate.poseBlockScore 15165 poses360To420 = (114712810 : Int) := by decide +kernel

private theorem host131Part07 : certificate.poseBlockScore 15165 poses420To480 = (453311070 : Int) := by decide +kernel

private theorem host131Part08 : certificate.poseBlockScore 15165 poses480To540 = (-1277052660 : Int) := by decide +kernel

private theorem host131Part09 : certificate.poseBlockScore 15165 poses540To600 = (1002986424 : Int) := by decide +kernel

private theorem host131Part10 : certificate.poseBlockScore 15165 poses600To660 = (-244054214 : Int) := by decide +kernel

private theorem host131Part11 : certificate.poseBlockScore 15165 poses660To720 = (2514620322 : Int) := by decide +kernel

private theorem host131_le : certificate.rowScore 15165 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host131Part00, host131Part01, host131Part02, host131Part03, host131Part04, host131Part05, host131Part06, host131Part07, host131Part08, host131Part09, host131Part10, host131Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host132Part00 : certificate.poseBlockScore 7099 poses000To060 = (242257756 : Int) := by decide +kernel

private theorem host132Part01 : certificate.poseBlockScore 7099 poses060To120 = (-137219358 : Int) := by decide +kernel

private theorem host132Part02 : certificate.poseBlockScore 7099 poses120To180 = (242257756 : Int) := by decide +kernel

private theorem host132Part03 : certificate.poseBlockScore 7099 poses180To240 = (-137219358 : Int) := by decide +kernel

private theorem host132Part04 : certificate.poseBlockScore 7099 poses240To300 = (419780876 : Int) := by decide +kernel

private theorem host132Part05 : certificate.poseBlockScore 7099 poses300To360 = (29780702 : Int) := by decide +kernel

private theorem host132Part06 : certificate.poseBlockScore 7099 poses360To420 = (972105746 : Int) := by decide +kernel

private theorem host132Part07 : certificate.poseBlockScore 7099 poses420To480 = (-493565080 : Int) := by decide +kernel

private theorem host132Part08 : certificate.poseBlockScore 7099 poses480To540 = (-640816948 : Int) := by decide +kernel

private theorem host132Part09 : certificate.poseBlockScore 7099 poses540To600 = (-85479428 : Int) := by decide +kernel

private theorem host132Part10 : certificate.poseBlockScore 7099 poses600To660 = (-629014686 : Int) := by decide +kernel

private theorem host132Part11 : certificate.poseBlockScore 7099 poses660To720 = (-136869458 : Int) := by decide +kernel

private theorem host132_le : certificate.rowScore 7099 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host132Part00, host132Part01, host132Part02, host132Part03, host132Part04, host132Part05, host132Part06, host132Part07, host132Part08, host132Part09, host132Part10, host132Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host133Part00 : certificate.poseBlockScore 28611 poses000To060 = (280248708 : Int) := by decide +kernel

private theorem host133Part01 : certificate.poseBlockScore 28611 poses060To120 = (532146972 : Int) := by decide +kernel

private theorem host133Part02 : certificate.poseBlockScore 28611 poses120To180 = (288380622 : Int) := by decide +kernel

private theorem host133Part03 : certificate.poseBlockScore 28611 poses180To240 = (-255843146 : Int) := by decide +kernel

private theorem host133Part04 : certificate.poseBlockScore 28611 poses240To300 = (288380622 : Int) := by decide +kernel

private theorem host133Part05 : certificate.poseBlockScore 28611 poses300To360 = (-255843146 : Int) := by decide +kernel

private theorem host133Part06 : certificate.poseBlockScore 28611 poses360To420 = (342775924 : Int) := by decide +kernel

private theorem host133Part07 : certificate.poseBlockScore 28611 poses420To480 = (-171610152 : Int) := by decide +kernel

private theorem host133Part08 : certificate.poseBlockScore 28611 poses480To540 = (174703712 : Int) := by decide +kernel

private theorem host133Part09 : certificate.poseBlockScore 28611 poses540To600 = (-3537940 : Int) := by decide +kernel

private theorem host133Part10 : certificate.poseBlockScore 28611 poses600To660 = (178516888 : Int) := by decide +kernel

private theorem host133Part11 : certificate.poseBlockScore 28611 poses660To720 = (1373872648 : Int) := by decide +kernel

private theorem host133_le : certificate.rowScore 28611 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host133Part00, host133Part01, host133Part02, host133Part03, host133Part04, host133Part05, host133Part06, host133Part07, host133Part08, host133Part09, host133Part10, host133Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host134Part00 : certificate.poseBlockScore 31545 poses000To060 = (1776718416 : Int) := by decide +kernel

private theorem host134Part01 : certificate.poseBlockScore 31545 poses060To120 = (206564320 : Int) := by decide +kernel

private theorem host134Part02 : certificate.poseBlockScore 31545 poses120To180 = (1374718240 : Int) := by decide +kernel

private theorem host134Part03 : certificate.poseBlockScore 31545 poses180To240 = (608564496 : Int) := by decide +kernel

private theorem host134Part04 : certificate.poseBlockScore 31545 poses240To300 = (1575718292 : Int) := by decide +kernel

private theorem host134Part05 : certificate.poseBlockScore 31545 poses300To360 = (407564444 : Int) := by decide +kernel

private theorem host134Part06 : certificate.poseBlockScore 31545 poses360To420 = (1776718416 : Int) := by decide +kernel

private theorem host134Part07 : certificate.poseBlockScore 31545 poses420To480 = (206564320 : Int) := by decide +kernel

private theorem host134Part08 : certificate.poseBlockScore 31545 poses480To540 = (1977718540 : Int) := by decide +kernel

private theorem host134Part09 : certificate.poseBlockScore 31545 poses540To600 = (5564196 : Int) := by decide +kernel

private theorem host134Part10 : certificate.poseBlockScore 31545 poses600To660 = (-3572617910 : Int) := by decide +kernel

private theorem host134Part11 : certificate.poseBlockScore 31545 poses660To720 = (-3572617910 : Int) := by decide +kernel

private theorem host134_le : certificate.rowScore 31545 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host134Part00, host134Part01, host134Part02, host134Part03, host134Part04, host134Part05, host134Part06, host134Part07, host134Part08, host134Part09, host134Part10, host134Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host135Part00 : certificate.poseBlockScore 22387 poses000To060 = (29357866 : Int) := by decide +kernel

private theorem host135Part01 : certificate.poseBlockScore 22387 poses060To120 = (-288891638 : Int) := by decide +kernel

private theorem host135Part02 : certificate.poseBlockScore 22387 poses120To180 = (-30415668 : Int) := by decide +kernel

private theorem host135Part03 : certificate.poseBlockScore 22387 poses180To240 = (-227029036 : Int) := by decide +kernel

private theorem host135Part04 : certificate.poseBlockScore 22387 poses240To300 = (320452048 : Int) := by decide +kernel

private theorem host135Part05 : certificate.poseBlockScore 22387 poses300To360 = (-577896752 : Int) := by decide +kernel

private theorem host135Part06 : certificate.poseBlockScore 22387 poses360To420 = (29357866 : Int) := by decide +kernel

private theorem host135Part07 : certificate.poseBlockScore 22387 poses420To480 = (-288891638 : Int) := by decide +kernel

private theorem host135Part08 : certificate.poseBlockScore 22387 poses480To540 = (-333206832 : Int) := by decide +kernel

private theorem host135Part09 : certificate.poseBlockScore 22387 poses540To600 = (-51605450 : Int) := by decide +kernel

private theorem host135Part10 : certificate.poseBlockScore 22387 poses600To660 = (-98670276 : Int) := by decide +kernel

private theorem host135Part11 : certificate.poseBlockScore 22387 poses660To720 = (-286142006 : Int) := by decide +kernel

private theorem host135_le : certificate.rowScore 22387 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host135Part00, host135Part01, host135Part02, host135Part03, host135Part04, host135Part05, host135Part06, host135Part07, host135Part08, host135Part09, host135Part10, host135Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows128To136_checked : certificate.checkRows [22142, 24182, 21497, 15165, 7099, 28611, 31545, 22387] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host128_le
  · exact host129_le
  · exact host130_le
  · exact host131_le
  · exact host132_le
  · exact host133_le
  · exact host134_le
  · exact host135_le

end Jacobson.Certificate.InducedPentagon.Numeric
