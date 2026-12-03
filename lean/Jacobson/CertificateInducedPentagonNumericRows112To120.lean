import Jacobson.CertificateInducedPentagonNumericData

namespace Jacobson.Certificate.InducedPentagon.Numeric

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host112Part00 : certificate.poseBlockScore 17023 poses000To060 = (2247635864 : Int) := by decide +kernel

private theorem host112Part01 : certificate.poseBlockScore 17023 poses060To120 = (1202443468 : Int) := by decide +kernel

private theorem host112Part02 : certificate.poseBlockScore 17023 poses120To180 = (293783696 : Int) := by decide +kernel

private theorem host112Part03 : certificate.poseBlockScore 17023 poses180To240 = (-257504284 : Int) := by decide +kernel

private theorem host112Part04 : certificate.poseBlockScore 17023 poses240To300 = (293783696 : Int) := by decide +kernel

private theorem host112Part05 : certificate.poseBlockScore 17023 poses300To360 = (-257504284 : Int) := by decide +kernel

private theorem host112Part06 : certificate.poseBlockScore 17023 poses360To420 = (205007712 : Int) := by decide +kernel

private theorem host112Part07 : certificate.poseBlockScore 17023 poses420To480 = (-168728300 : Int) := by decide +kernel

private theorem host112Part08 : certificate.poseBlockScore 17023 poses480To540 = (-395923936 : Int) := by decide +kernel

private theorem host112Part09 : certificate.poseBlockScore 17023 poses540To600 = (2743480 : Int) := by decide +kernel

private theorem host112Part10 : certificate.poseBlockScore 17023 poses600To660 = (-395923936 : Int) := by decide +kernel

private theorem host112Part11 : certificate.poseBlockScore 17023 poses660To720 = (2743480 : Int) := by decide +kernel

private theorem host112_le : certificate.rowScore 17023 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host112Part00, host112Part01, host112Part02, host112Part03, host112Part04, host112Part05, host112Part06, host112Part07, host112Part08, host112Part09, host112Part10, host112Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host113Part00 : certificate.poseBlockScore 13117 poses000To060 = (757067888 : Int) := by decide +kernel

private theorem host113Part01 : certificate.poseBlockScore 13117 poses060To120 = (87535730 : Int) := by decide +kernel

private theorem host113Part02 : certificate.poseBlockScore 13117 poses120To180 = (-541476294 : Int) := by decide +kernel

private theorem host113Part03 : certificate.poseBlockScore 13117 poses180To240 = (-1191435016 : Int) := by decide +kernel

private theorem host113Part04 : certificate.poseBlockScore 13117 poses240To300 = (-38210456 : Int) := by decide +kernel

private theorem host113Part05 : certificate.poseBlockScore 13117 poses300To360 = (166874582 : Int) := by decide +kernel

private theorem host113Part06 : certificate.poseBlockScore 13117 poses360To420 = (122536496 : Int) := by decide +kernel

private theorem host113Part07 : certificate.poseBlockScore 13117 poses420To480 = (262758636 : Int) := by decide +kernel

private theorem host113Part08 : certificate.poseBlockScore 13117 poses480To540 = (-1140754860 : Int) := by decide +kernel

private theorem host113Part09 : certificate.poseBlockScore 13117 poses540To600 = (-183276580 : Int) := by decide +kernel

private theorem host113Part10 : certificate.poseBlockScore 13117 poses600To660 = (-135332964 : Int) := by decide +kernel

private theorem host113Part11 : certificate.poseBlockScore 13117 poses660To720 = (578507264 : Int) := by decide +kernel

private theorem host113_le : certificate.rowScore 13117 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host113Part00, host113Part01, host113Part02, host113Part03, host113Part04, host113Part05, host113Part06, host113Part07, host113Part08, host113Part09, host113Part10, host113Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host114Part00 : certificate.poseBlockScore 21118 poses000To060 = (713365454 : Int) := by decide +kernel

private theorem host114Part01 : certificate.poseBlockScore 21118 poses060To120 = (-479624660 : Int) := by decide +kernel

private theorem host114Part02 : certificate.poseBlockScore 21118 poses120To180 = (1704129612 : Int) := by decide +kernel

private theorem host114Part03 : certificate.poseBlockScore 21118 poses180To240 = (224050232 : Int) := by decide +kernel

private theorem host114Part04 : certificate.poseBlockScore 21118 poses240To300 = (-412012682 : Int) := by decide +kernel

private theorem host114Part05 : certificate.poseBlockScore 21118 poses300To360 = (-518812032 : Int) := by decide +kernel

private theorem host114Part06 : certificate.poseBlockScore 21118 poses360To420 = (-479624660 : Int) := by decide +kernel

private theorem host114Part07 : certificate.poseBlockScore 21118 poses420To480 = (713365454 : Int) := by decide +kernel

private theorem host114Part08 : certificate.poseBlockScore 21118 poses480To540 = (-1024586986 : Int) := by decide +kernel

private theorem host114Part09 : certificate.poseBlockScore 21118 poses540To600 = (93762272 : Int) := by decide +kernel

private theorem host114Part10 : certificate.poseBlockScore 21118 poses600To660 = (1175401712 : Int) := by decide +kernel

private theorem host114Part11 : certificate.poseBlockScore 21118 poses660To720 = (752778132 : Int) := by decide +kernel

private theorem host114_le : certificate.rowScore 21118 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host114Part00, host114Part01, host114Part02, host114Part03, host114Part04, host114Part05, host114Part06, host114Part07, host114Part08, host114Part09, host114Part10, host114Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host115Part00 : certificate.poseBlockScore 22134 poses000To060 = (-367412504 : Int) := by decide +kernel

private theorem host115Part01 : certificate.poseBlockScore 22134 poses060To120 = (-324651920 : Int) := by decide +kernel

private theorem host115Part02 : certificate.poseBlockScore 22134 poses120To180 = (68658896 : Int) := by decide +kernel

private theorem host115Part03 : certificate.poseBlockScore 22134 poses180To240 = (2325927736 : Int) := by decide +kernel

private theorem host115Part04 : certificate.poseBlockScore 22134 poses240To300 = (-521357544 : Int) := by decide +kernel

private theorem host115Part05 : certificate.poseBlockScore 22134 poses300To360 = (1027232 : Int) := by decide +kernel

private theorem host115Part06 : certificate.poseBlockScore 22134 poses360To420 = (-173723298 : Int) := by decide +kernel

private theorem host115Part07 : certificate.poseBlockScore 22134 poses420To480 = (-346607014 : Int) := by decide +kernel

private theorem host115Part08 : certificate.poseBlockScore 22134 poses480To540 = (-367412504 : Int) := by decide +kernel

private theorem host115Part09 : certificate.poseBlockScore 22134 poses540To600 = (-324651920 : Int) := by decide +kernel

private theorem host115Part10 : certificate.poseBlockScore 22134 poses600To660 = (2663802576 : Int) := by decide +kernel

private theorem host115Part11 : certificate.poseBlockScore 22134 poses660To720 = (139463900 : Int) := by decide +kernel

private theorem host115_le : certificate.rowScore 22134 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host115Part00, host115Part01, host115Part02, host115Part03, host115Part04, host115Part05, host115Part06, host115Part07, host115Part08, host115Part09, host115Part10, host115Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host116Part00 : certificate.poseBlockScore 6971 poses000To060 = (452717020 : Int) := by decide +kernel

private theorem host116Part01 : certificate.poseBlockScore 6971 poses060To120 = (328460204 : Int) := by decide +kernel

private theorem host116Part02 : certificate.poseBlockScore 6971 poses120To180 = (-692691144 : Int) := by decide +kernel

private theorem host116Part03 : certificate.poseBlockScore 6971 poses180To240 = (-517439536 : Int) := by decide +kernel

private theorem host116Part04 : certificate.poseBlockScore 6971 poses240To300 = (213744164 : Int) := by decide +kernel

private theorem host116Part05 : certificate.poseBlockScore 6971 poses300To360 = (567433060 : Int) := by decide +kernel

private theorem host116Part06 : certificate.poseBlockScore 6971 poses360To420 = (210896600 : Int) := by decide +kernel

private theorem host116Part07 : certificate.poseBlockScore 6971 poses420To480 = (320016864 : Int) := by decide +kernel

private theorem host116Part08 : certificate.poseBlockScore 6971 poses480To540 = (446263828 : Int) := by decide +kernel

private theorem host116Part09 : certificate.poseBlockScore 6971 poses540To600 = (84649636 : Int) := by decide +kernel

private theorem host116Part10 : certificate.poseBlockScore 6971 poses600To660 = (-284328512 : Int) := by decide +kernel

private theorem host116Part11 : certificate.poseBlockScore 6971 poses660To720 = (-925802168 : Int) := by decide +kernel

private theorem host116_le : certificate.rowScore 6971 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host116Part00, host116Part01, host116Part02, host116Part03, host116Part04, host116Part05, host116Part06, host116Part07, host116Part08, host116Part09, host116Part10, host116Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host117Part00 : certificate.poseBlockScore 15770 poses000To060 = (338269136 : Int) := by decide +kernel

private theorem host117Part01 : certificate.poseBlockScore 15770 poses060To120 = (348892284 : Int) := by decide +kernel

private theorem host117Part02 : certificate.poseBlockScore 15770 poses120To180 = (331004604 : Int) := by decide +kernel

private theorem host117Part03 : certificate.poseBlockScore 15770 poses180To240 = (288352856 : Int) := by decide +kernel

private theorem host117Part04 : certificate.poseBlockScore 15770 poses240To300 = (338269136 : Int) := by decide +kernel

private theorem host117Part05 : certificate.poseBlockScore 15770 poses300To360 = (348892284 : Int) := by decide +kernel

private theorem host117Part06 : certificate.poseBlockScore 15770 poses360To420 = (330801400 : Int) := by decide +kernel

private theorem host117Part07 : certificate.poseBlockScore 15770 poses420To480 = (288556060 : Int) := by decide +kernel

private theorem host117Part08 : certificate.poseBlockScore 15770 poses480To540 = (-176919156 : Int) := by decide +kernel

private theorem host117Part09 : certificate.poseBlockScore 15770 poses540To600 = (256377752 : Int) := by decide +kernel

private theorem host117Part10 : certificate.poseBlockScore 15770 poses600To660 = (-176919156 : Int) := by decide +kernel

private theorem host117Part11 : certificate.poseBlockScore 15770 poses660To720 = (256377752 : Int) := by decide +kernel

private theorem host117_le : certificate.rowScore 15770 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host117Part00, host117Part01, host117Part02, host117Part03, host117Part04, host117Part05, host117Part06, host117Part07, host117Part08, host117Part09, host117Part10, host117Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host118Part00 : certificate.poseBlockScore 31289 poses000To060 = (521690464 : Int) := by decide +kernel

private theorem host118Part01 : certificate.poseBlockScore 31289 poses060To120 = (-125195558 : Int) := by decide +kernel

private theorem host118Part02 : certificate.poseBlockScore 31289 poses120To180 = (-1474813616 : Int) := by decide +kernel

private theorem host118Part03 : certificate.poseBlockScore 31289 poses180To240 = (1089787448 : Int) := by decide +kernel

private theorem host118Part04 : certificate.poseBlockScore 31289 poses240To300 = (190816548 : Int) := by decide +kernel

private theorem host118Part05 : certificate.poseBlockScore 31289 poses300To360 = (205678358 : Int) := by decide +kernel

private theorem host118Part06 : certificate.poseBlockScore 31289 poses360To420 = (140297296 : Int) := by decide +kernel

private theorem host118Part07 : certificate.poseBlockScore 31289 poses420To480 = (587610112 : Int) := by decide +kernel

private theorem host118Part08 : certificate.poseBlockScore 31289 poses480To540 = (962539076 : Int) := by decide +kernel

private theorem host118Part09 : certificate.poseBlockScore 31289 poses540To600 = (-234631668 : Int) := by decide +kernel

private theorem host118Part10 : certificate.poseBlockScore 31289 poses600To660 = (1063101916 : Int) := by decide +kernel

private theorem host118Part11 : certificate.poseBlockScore 31289 poses660To720 = (-521455868 : Int) := by decide +kernel

private theorem host118_le : certificate.rowScore 31289 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host118Part00, host118Part01, host118Part02, host118Part03, host118Part04, host118Part05, host118Part06, host118Part07, host118Part08, host118Part09, host118Part10, host118Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host119Part00 : certificate.poseBlockScore 6973 poses000To060 = (-28041466 : Int) := by decide +kernel

private theorem host119Part01 : certificate.poseBlockScore 6973 poses060To120 = (177080730 : Int) := by decide +kernel

private theorem host119Part02 : certificate.poseBlockScore 6973 poses120To180 = (53616644 : Int) := by decide +kernel

private theorem host119Part03 : certificate.poseBlockScore 6973 poses180To240 = (61488530 : Int) := by decide +kernel

private theorem host119Part04 : certificate.poseBlockScore 6973 poses240To300 = (-969845178 : Int) := by decide +kernel

private theorem host119Part05 : certificate.poseBlockScore 6973 poses300To360 = (-1270637106 : Int) := by decide +kernel

private theorem host119Part06 : certificate.poseBlockScore 6973 poses360To420 = (673343316 : Int) := by decide +kernel

private theorem host119Part07 : certificate.poseBlockScore 6973 poses420To480 = (1141436172 : Int) := by decide +kernel

private theorem host119Part08 : certificate.poseBlockScore 6973 poses480To540 = (-1056684704 : Int) := by decide +kernel

private theorem host119Part09 : certificate.poseBlockScore 6973 poses540To600 = (-280984140 : Int) := by decide +kernel

private theorem host119Part10 : certificate.poseBlockScore 6973 poses600To660 = (-351495648 : Int) := by decide +kernel

private theorem host119Part11 : certificate.poseBlockScore 6973 poses660To720 = (466600822 : Int) := by decide +kernel

private theorem host119_le : certificate.rowScore 6973 ≤ certificate.upper := by
  unfold Certificate.rowScore
  simp only [partition,List.map_cons,List.map_nil,host119Part00, host119Part01, host119Part02, host119Part03, host119Part04, host119Part05, host119Part06, host119Part07, host119Part08, host119Part09, host119Part10, host119Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows112To120_checked : certificate.checkRows [17023, 13117, 21118, 22134, 6971, 15770, 31289, 6973] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host112_le
  · exact host113_le
  · exact host114_le
  · exact host115_le
  · exact host116_le
  · exact host117_le
  · exact host118_le
  · exact host119_le

end Jacobson.Certificate.InducedPentagon.Numeric
