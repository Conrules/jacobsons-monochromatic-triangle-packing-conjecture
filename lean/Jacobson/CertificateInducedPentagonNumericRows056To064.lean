import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host056Part00 : certificate.poseBlockScore 4841 poses000To060 = (-52736954 : Int) := by decide +kernel

private theorem host056Part01 : certificate.poseBlockScore 4841 poses060To120 = (631901976 : Int) := by decide +kernel

private theorem host056Part02 : certificate.poseBlockScore 4841 poses120To180 = (736279946 : Int) := by decide +kernel

private theorem host056Part03 : certificate.poseBlockScore 4841 poses180To240 = (343781350 : Int) := by decide +kernel

private theorem host056Part04 : certificate.poseBlockScore 4841 poses240To300 = (2178004 : Int) := by decide +kernel

private theorem host056Part05 : certificate.poseBlockScore 4841 poses300To360 = (576987018 : Int) := by decide +kernel

private theorem host056Part06 : certificate.poseBlockScore 4841 poses360To420 = (327721950 : Int) := by decide +kernel

private theorem host056Part07 : certificate.poseBlockScore 4841 poses420To480 = (-714351980 : Int) := by decide +kernel

private theorem host056Part08 : certificate.poseBlockScore 4841 poses480To540 = (-843821524 : Int) := by decide +kernel

private theorem host056Part09 : certificate.poseBlockScore 4841 poses540To600 = (457191494 : Int) := by decide +kernel

private theorem host056Part10 : certificate.poseBlockScore 4841 poses600To660 = (678481306 : Int) := by decide +kernel

private theorem host056Part11 : certificate.poseBlockScore 4841 poses660To720 = (628361882 : Int) := by decide +kernel

private theorem host056_le : certificate.rowScore 4841 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host056Part00, host056Part01, host056Part02, host056Part03, host056Part04, host056Part05, host056Part06, host056Part07, host056Part08, host056Part09, host056Part10, host056Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host057Part00 : certificate.poseBlockScore 2887 poses000To060 = (96040568 : Int) := by decide +kernel

private theorem host057Part01 : certificate.poseBlockScore 2887 poses060To120 = (509775824 : Int) := by decide +kernel

private theorem host057Part02 : certificate.poseBlockScore 2887 poses120To180 = (-782908320 : Int) := by decide +kernel

private theorem host057Part03 : certificate.poseBlockScore 2887 poses180To240 = (572076380 : Int) := by decide +kernel

private theorem host057Part04 : certificate.poseBlockScore 2887 poses240To300 = (-782908320 : Int) := by decide +kernel

private theorem host057Part05 : certificate.poseBlockScore 2887 poses300To360 = (572076380 : Int) := by decide +kernel

private theorem host057Part06 : certificate.poseBlockScore 2887 poses360To420 = (96040568 : Int) := by decide +kernel

private theorem host057Part07 : certificate.poseBlockScore 2887 poses420To480 = (509775824 : Int) := by decide +kernel

private theorem host057Part08 : certificate.poseBlockScore 2887 poses480To540 = (785951040 : Int) := by decide +kernel

private theorem host057Part09 : certificate.poseBlockScore 2887 poses540To600 = (704611392 : Int) := by decide +kernel

private theorem host057Part10 : certificate.poseBlockScore 2887 poses600To660 = (-52783260 : Int) := by decide +kernel

private theorem host057Part11 : certificate.poseBlockScore 2887 poses660To720 = (544454816 : Int) := by decide +kernel

private theorem host057_le : certificate.rowScore 2887 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host057Part00, host057Part01, host057Part02, host057Part03, host057Part04, host057Part05, host057Part06, host057Part07, host057Part08, host057Part09, host057Part10, host057Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host058Part00 : certificate.poseBlockScore 22216 poses000To060 = (-356866872 : Int) := by decide +kernel

private theorem host058Part01 : certificate.poseBlockScore 22216 poses060To120 = (131093952 : Int) := by decide +kernel

private theorem host058Part02 : certificate.poseBlockScore 22216 poses120To180 = (54864496 : Int) := by decide +kernel

private theorem host058Part03 : certificate.poseBlockScore 22216 poses180To240 = (231068996 : Int) := by decide +kernel

private theorem host058Part04 : certificate.poseBlockScore 22216 poses240To300 = (54864496 : Int) := by decide +kernel

private theorem host058Part05 : certificate.poseBlockScore 22216 poses300To360 = (231068996 : Int) := by decide +kernel

private theorem host058Part06 : certificate.poseBlockScore 22216 poses360To420 = (-981210728 : Int) := by decide +kernel

private theorem host058Part07 : certificate.poseBlockScore 22216 poses420To480 = (41039616 : Int) := by decide +kernel

private theorem host058Part08 : certificate.poseBlockScore 22216 poses480To540 = (2223698340 : Int) := by decide +kernel

private theorem host058Part09 : certificate.poseBlockScore 22216 poses540To600 = (1368192844 : Int) := by decide +kernel

private theorem host058Part10 : certificate.poseBlockScore 22216 poses600To660 = (-356866872 : Int) := by decide +kernel

private theorem host058Part11 : certificate.poseBlockScore 22216 poses660To720 = (131093952 : Int) := by decide +kernel

private theorem host058_le : certificate.rowScore 22216 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host058Part00, host058Part01, host058Part02, host058Part03, host058Part04, host058Part05, host058Part06, host058Part07, host058Part08, host058Part09, host058Part10, host058Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host059Part00 : certificate.poseBlockScore 4001 poses000To060 = (-426955696 : Int) := by decide +kernel

private theorem host059Part01 : certificate.poseBlockScore 4001 poses060To120 = (-225079608 : Int) := by decide +kernel

private theorem host059Part02 : certificate.poseBlockScore 4001 poses120To180 = (445471608 : Int) := by decide +kernel

private theorem host059Part03 : certificate.poseBlockScore 4001 poses180To240 = (-36264704 : Int) := by decide +kernel

private theorem host059Part04 : certificate.poseBlockScore 4001 poses240To300 = (198989340 : Int) := by decide +kernel

private theorem host059Part05 : certificate.poseBlockScore 4001 poses300To360 = (210217564 : Int) := by decide +kernel

private theorem host059Part06 : certificate.poseBlockScore 4001 poses360To420 = (-426955696 : Int) := by decide +kernel

private theorem host059Part07 : certificate.poseBlockScore 4001 poses420To480 = (-225079608 : Int) := by decide +kernel

private theorem host059Part08 : certificate.poseBlockScore 4001 poses480To540 = (-459064072 : Int) := by decide +kernel

private theorem host059Part09 : certificate.poseBlockScore 4001 poses540To600 = (-112471164 : Int) := by decide +kernel

private theorem host059Part10 : certificate.poseBlockScore 4001 poses600To660 = (-459064072 : Int) := by decide +kernel

private theorem host059Part11 : certificate.poseBlockScore 4001 poses660To720 = (-112471164 : Int) := by decide +kernel

private theorem host059_le : certificate.rowScore 4001 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host059Part00, host059Part01, host059Part02, host059Part03, host059Part04, host059Part05, host059Part06, host059Part07, host059Part08, host059Part09, host059Part10, host059Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host060Part00 : certificate.poseBlockScore 8814 poses000To060 = (-683736580 : Int) := by decide +kernel

private theorem host060Part01 : certificate.poseBlockScore 8814 poses060To120 = (1046687328 : Int) := by decide +kernel

private theorem host060Part02 : certificate.poseBlockScore 8814 poses120To180 = (337819506 : Int) := by decide +kernel

private theorem host060Part03 : certificate.poseBlockScore 8814 poses180To240 = (-174255852 : Int) := by decide +kernel

private theorem host060Part04 : certificate.poseBlockScore 8814 poses240To300 = (-460621614 : Int) := by decide +kernel

private theorem host060Part05 : certificate.poseBlockScore 8814 poses300To360 = (-529515460 : Int) := by decide +kernel

private theorem host060Part06 : certificate.poseBlockScore 8814 poses360To420 = (-572398776 : Int) := by decide +kernel

private theorem host060Part07 : certificate.poseBlockScore 8814 poses420To480 = (-970919216 : Int) := by decide +kernel

private theorem host060Part08 : certificate.poseBlockScore 8814 poses480To540 = (-376791474 : Int) := by decide +kernel

private theorem host060Part09 : certificate.poseBlockScore 8814 poses540To600 = (1500729458 : Int) := by decide +kernel

private theorem host060Part10 : certificate.poseBlockScore 8814 poses600To660 = (-428412210 : Int) := by decide +kernel

private theorem host060Part11 : certificate.poseBlockScore 8814 poses660To720 = (-211611474 : Int) := by decide +kernel

private theorem host060_le : certificate.rowScore 8814 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host060Part00, host060Part01, host060Part02, host060Part03, host060Part04, host060Part05, host060Part06, host060Part07, host060Part08, host060Part09, host060Part10, host060Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host061Part00 : certificate.poseBlockScore 18152 poses000To060 = (-471710792 : Int) := by decide +kernel

private theorem host061Part01 : certificate.poseBlockScore 18152 poses060To120 = (-429328932 : Int) := by decide +kernel

private theorem host061Part02 : certificate.poseBlockScore 18152 poses120To180 = (292000212 : Int) := by decide +kernel

private theorem host061Part03 : certificate.poseBlockScore 18152 poses180To240 = (-450794280 : Int) := by decide +kernel

private theorem host061Part04 : certificate.poseBlockScore 18152 poses240To300 = (292000212 : Int) := by decide +kernel

private theorem host061Part05 : certificate.poseBlockScore 18152 poses300To360 = (-450794280 : Int) := by decide +kernel

private theorem host061Part06 : certificate.poseBlockScore 18152 poses360To420 = (848490088 : Int) := by decide +kernel

private theorem host061Part07 : certificate.poseBlockScore 18152 poses420To480 = (2849069260 : Int) := by decide +kernel

private theorem host061Part08 : certificate.poseBlockScore 18152 poses480To540 = (303625652 : Int) := by decide +kernel

private theorem host061Part09 : certificate.poseBlockScore 18152 poses540To600 = (891304984 : Int) := by decide +kernel

private theorem host061Part10 : certificate.poseBlockScore 18152 poses600To660 = (-471710792 : Int) := by decide +kernel

private theorem host061Part11 : certificate.poseBlockScore 18152 poses660To720 = (-429328932 : Int) := by decide +kernel

private theorem host061_le : certificate.rowScore 18152 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host061Part00, host061Part01, host061Part02, host061Part03, host061Part04, host061Part05, host061Part06, host061Part07, host061Part08, host061Part09, host061Part10, host061Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host062Part00 : certificate.poseBlockScore 20353 poses000To060 = (908798300 : Int) := by decide +kernel

private theorem host062Part01 : certificate.poseBlockScore 20353 poses060To120 = (-430782660 : Int) := by decide +kernel

private theorem host062Part02 : certificate.poseBlockScore 20353 poses120To180 = (1360074064 : Int) := by decide +kernel

private theorem host062Part03 : certificate.poseBlockScore 20353 poses180To240 = (-47326876 : Int) := by decide +kernel

private theorem host062Part04 : certificate.poseBlockScore 20353 poses240To300 = (1014321196 : Int) := by decide +kernel

private theorem host062Part05 : certificate.poseBlockScore 20353 poses300To360 = (298425992 : Int) := by decide +kernel

private theorem host062Part06 : certificate.poseBlockScore 20353 poses360To420 = (908798300 : Int) := by decide +kernel

private theorem host062Part07 : certificate.poseBlockScore 20353 poses420To480 = (-430782660 : Int) := by decide +kernel

private theorem host062Part08 : certificate.poseBlockScore 20353 poses480To540 = (-838533964 : Int) := by decide +kernel

private theorem host062Part09 : certificate.poseBlockScore 20353 poses540To600 = (-483741012 : Int) := by decide +kernel

private theorem host062Part10 : certificate.poseBlockScore 20353 poses600To660 = (-838533964 : Int) := by decide +kernel

private theorem host062Part11 : certificate.poseBlockScore 20353 poses660To720 = (-483741012 : Int) := by decide +kernel

private theorem host062_le : certificate.rowScore 20353 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host062Part00, host062Part01, host062Part02, host062Part03, host062Part04, host062Part05, host062Part06, host062Part07, host062Part08, host062Part09, host062Part10, host062Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host063Part00 : certificate.poseBlockScore 16999 poses000To060 = (-58820044 : Int) := by decide +kernel

private theorem host063Part01 : certificate.poseBlockScore 16999 poses060To120 = (325886944 : Int) := by decide +kernel

private theorem host063Part02 : certificate.poseBlockScore 16999 poses120To180 = (-58820044 : Int) := by decide +kernel

private theorem host063Part03 : certificate.poseBlockScore 16999 poses180To240 = (325886944 : Int) := by decide +kernel

private theorem host063Part04 : certificate.poseBlockScore 16999 poses240To300 = (-58820044 : Int) := by decide +kernel

private theorem host063Part05 : certificate.poseBlockScore 16999 poses300To360 = (325886944 : Int) := by decide +kernel

private theorem host063Part06 : certificate.poseBlockScore 16999 poses360To420 = (-58820044 : Int) := by decide +kernel

private theorem host063Part07 : certificate.poseBlockScore 16999 poses420To480 = (325886944 : Int) := by decide +kernel

private theorem host063Part08 : certificate.poseBlockScore 16999 poses480To540 = (317464948 : Int) := by decide +kernel

private theorem host063Part09 : certificate.poseBlockScore 16999 poses540To600 = (534012380 : Int) := by decide +kernel

private theorem host063Part10 : certificate.poseBlockScore 16999 poses600To660 = (317464948 : Int) := by decide +kernel

private theorem host063Part11 : certificate.poseBlockScore 16999 poses660To720 = (534012380 : Int) := by decide +kernel

private theorem host063_le : certificate.rowScore 16999 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host063Part00, host063Part01, host063Part02, host063Part03, host063Part04, host063Part05, host063Part06, host063Part07, host063Part08, host063Part09, host063Part10, host063Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows056To064_checked : certificate.checkRows [4841, 2887, 22216, 4001, 8814, 18152, 20353, 16999] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host056_le
  · exact host057_le
  · exact host058_le
  · exact host059_le
  · exact host060_le
  · exact host061_le
  · exact host062_le
  · exact host063_le

end Jacobson.Certificate.InducedPentagon.Numeric
