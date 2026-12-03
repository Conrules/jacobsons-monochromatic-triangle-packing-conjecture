import Jacobson.CertificateInducedPentagonData
import Jacobson.CertificateInducedPentagonFast

namespace Jacobson.Certificate.InducedPentagon

open Flags

set_option maxRecDepth 16000
set_option maxHeartbeats 0

open RootNumerics.Poses060

set_option Elab.async false

private theorem host008Part00 : certificate.poseBlockScore 16420 poses000To060 = (231031096 : Int) := by decide +kernel

private theorem host008Part01 : certificate.poseBlockScore 16420 poses060To120 = (231031096 : Int) := by decide +kernel

private theorem host008Part02 : certificate.poseBlockScore 16420 poses120To180 = (315715084 : Int) := by decide +kernel

private theorem host008Part03 : certificate.poseBlockScore 16420 poses180To240 = (146347108 : Int) := by decide +kernel

private theorem host008Part04 : certificate.poseBlockScore 16420 poses240To300 = (315715084 : Int) := by decide +kernel

private theorem host008Part05 : certificate.poseBlockScore 16420 poses300To360 = (146347108 : Int) := by decide +kernel

private theorem host008Part06 : certificate.poseBlockScore 16420 poses360To420 = (231031096 : Int) := by decide +kernel

private theorem host008Part07 : certificate.poseBlockScore 16420 poses420To480 = (231031096 : Int) := by decide +kernel

private theorem host008Part08 : certificate.poseBlockScore 16420 poses480To540 = (146347108 : Int) := by decide +kernel

private theorem host008Part09 : certificate.poseBlockScore 16420 poses540To600 = (315715084 : Int) := by decide +kernel

private theorem host008Part10 : certificate.poseBlockScore 16420 poses600To660 = (146347108 : Int) := by decide +kernel

private theorem host008Part11 : certificate.poseBlockScore 16420 poses660To720 = (315715084 : Int) := by decide +kernel

private theorem host008_le : certificate.rowScore 16420 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host008Part00, host008Part01, host008Part02, host008Part03, host008Part04, host008Part05, host008Part06, host008Part07, host008Part08, host008Part09, host008Part10, host008Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host009Part00 : certificate.poseBlockScore 16412 poses000To060 = (422411980 : Int) := by decide +kernel

private theorem host009Part01 : certificate.poseBlockScore 16412 poses060To120 = (798496508 : Int) := by decide +kernel

private theorem host009Part02 : certificate.poseBlockScore 16412 poses120To180 = (289324132 : Int) := by decide +kernel

private theorem host009Part03 : certificate.poseBlockScore 16412 poses180To240 = (352930300 : Int) := by decide +kernel

private theorem host009Part04 : certificate.poseBlockScore 16412 poses240To300 = (289324132 : Int) := by decide +kernel

private theorem host009Part05 : certificate.poseBlockScore 16412 poses300To360 = (352930300 : Int) := by decide +kernel

private theorem host009Part06 : certificate.poseBlockScore 16412 poses360To420 = (403630056 : Int) := by decide +kernel

private theorem host009Part07 : certificate.poseBlockScore 16412 poses420To480 = (-88177432 : Int) := by decide +kernel

private theorem host009Part08 : certificate.poseBlockScore 16412 poses480To540 = (232191712 : Int) := by decide +kernel

private theorem host009Part09 : certificate.poseBlockScore 16412 poses540To600 = (-256444472 : Int) := by decide +kernel

private theorem host009Part10 : certificate.poseBlockScore 16412 poses600To660 = (232191712 : Int) := by decide +kernel

private theorem host009Part11 : certificate.poseBlockScore 16412 poses660To720 = (-256444472 : Int) := by decide +kernel

private theorem host009_le : certificate.rowScore 16412 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host009Part00, host009Part01, host009Part02, host009Part03, host009Part04, host009Part05, host009Part06, host009Part07, host009Part08, host009Part09, host009Part10, host009Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host010Part00 : certificate.poseBlockScore 24588 poses000To060 = (353863068 : Int) := by decide +kernel

private theorem host010Part01 : certificate.poseBlockScore 24588 poses060To120 = (-11351660 : Int) := by decide +kernel

private theorem host010Part02 : certificate.poseBlockScore 24588 poses120To180 = (317809284 : Int) := by decide +kernel

private theorem host010Part03 : certificate.poseBlockScore 24588 poses180To240 = (383135004 : Int) := by decide +kernel

private theorem host010Part04 : certificate.poseBlockScore 24588 poses240To300 = (317809284 : Int) := by decide +kernel

private theorem host010Part05 : certificate.poseBlockScore 24588 poses300To360 = (383135004 : Int) := by decide +kernel

private theorem host010Part06 : certificate.poseBlockScore 24588 poses360To420 = (353863068 : Int) := by decide +kernel

private theorem host010Part07 : certificate.poseBlockScore 24588 poses420To480 = (-11351660 : Int) := by decide +kernel

private theorem host010Part08 : certificate.poseBlockScore 24588 poses480To540 = (382175372 : Int) := by decide +kernel

private theorem host010Part09 : certificate.poseBlockScore 24588 poses540To600 = (-39663964 : Int) := by decide +kernel

private theorem host010Part10 : certificate.poseBlockScore 24588 poses600To660 = (353863068 : Int) := by decide +kernel

private theorem host010Part11 : certificate.poseBlockScore 24588 poses660To720 = (-11351660 : Int) := by decide +kernel

private theorem host010_le : certificate.rowScore 24588 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host010Part00, host010Part01, host010Part02, host010Part03, host010Part04, host010Part05, host010Part06, host010Part07, host010Part08, host010Part09, host010Part10, host010Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host011Part00 : certificate.poseBlockScore 10512 poses000To060 = (-269459876 : Int) := by decide +kernel

private theorem host011Part01 : certificate.poseBlockScore 10512 poses060To120 = (-105097852 : Int) := by decide +kernel

private theorem host011Part02 : certificate.poseBlockScore 10512 poses120To180 = (-269459876 : Int) := by decide +kernel

private theorem host011Part03 : certificate.poseBlockScore 10512 poses180To240 = (-105097852 : Int) := by decide +kernel

private theorem host011Part04 : certificate.poseBlockScore 10512 poses240To300 = (-269459876 : Int) := by decide +kernel

private theorem host011Part05 : certificate.poseBlockScore 10512 poses300To360 = (-105097852 : Int) := by decide +kernel

private theorem host011Part06 : certificate.poseBlockScore 10512 poses360To420 = (-269459876 : Int) := by decide +kernel

private theorem host011Part07 : certificate.poseBlockScore 10512 poses420To480 = (-105097852 : Int) := by decide +kernel

private theorem host011Part08 : certificate.poseBlockScore 10512 poses480To540 = (423619984 : Int) := by decide +kernel

private theorem host011Part09 : certificate.poseBlockScore 10512 poses540To600 = (559322360 : Int) := by decide +kernel

private theorem host011Part10 : certificate.poseBlockScore 10512 poses600To660 = (2025171972 : Int) := by decide +kernel

private theorem host011Part11 : certificate.poseBlockScore 10512 poses660To720 = (1262572812 : Int) := by decide +kernel

private theorem host011_le : certificate.rowScore 10512 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host011Part00, host011Part01, host011Part02, host011Part03, host011Part04, host011Part05, host011Part06, host011Part07, host011Part08, host011Part09, host011Part10, host011Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host012Part00 : certificate.poseBlockScore 4680 poses000To060 = (80326500 : Int) := by decide +kernel

private theorem host012Part01 : certificate.poseBlockScore 4680 poses060To120 = (-425653656 : Int) := by decide +kernel

private theorem host012Part02 : certificate.poseBlockScore 4680 poses120To180 = (178979342 : Int) := by decide +kernel

private theorem host012Part03 : certificate.poseBlockScore 4680 poses180To240 = (79202378 : Int) := by decide +kernel

private theorem host012Part04 : certificate.poseBlockScore 4680 poses240To300 = (178979342 : Int) := by decide +kernel

private theorem host012Part05 : certificate.poseBlockScore 4680 poses300To360 = (79202378 : Int) := by decide +kernel

private theorem host012Part06 : certificate.poseBlockScore 4680 poses360To420 = (23180700 : Int) := by decide +kernel

private theorem host012Part07 : certificate.poseBlockScore 4680 poses420To480 = (686347020 : Int) := by decide +kernel

private theorem host012Part08 : certificate.poseBlockScore 4680 poses480To540 = (413078096 : Int) := by decide +kernel

private theorem host012Part09 : certificate.poseBlockScore 4680 poses540To600 = (779347836 : Int) := by decide +kernel

private theorem host012Part10 : certificate.poseBlockScore 4680 poses600To660 = (357206900 : Int) := by decide +kernel

private theorem host012Part11 : certificate.poseBlockScore 4680 poses660To720 = (342161428 : Int) := by decide +kernel

private theorem host012_le : certificate.rowScore 4680 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host012Part00, host012Part01, host012Part02, host012Part03, host012Part04, host012Part05, host012Part06, host012Part07, host012Part08, host012Part09, host012Part10, host012Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host013Part00 : certificate.poseBlockScore 8290 poses000To060 = (-495052236 : Int) := by decide +kernel

private theorem host013Part01 : certificate.poseBlockScore 8290 poses060To120 = (260321904 : Int) := by decide +kernel

private theorem host013Part02 : certificate.poseBlockScore 8290 poses120To180 = (-876623984 : Int) := by decide +kernel

private theorem host013Part03 : certificate.poseBlockScore 8290 poses180To240 = (85415368 : Int) := by decide +kernel

private theorem host013Part04 : certificate.poseBlockScore 8290 poses240To300 = (-80024368 : Int) := by decide +kernel

private theorem host013Part05 : certificate.poseBlockScore 8290 poses300To360 = (78287392 : Int) := by decide +kernel

private theorem host013Part06 : certificate.poseBlockScore 8290 poses360To420 = (48879362 : Int) := by decide +kernel

private theorem host013Part07 : certificate.poseBlockScore 8290 poses420To480 = (-50616338 : Int) := by decide +kernel

private theorem host013Part08 : certificate.poseBlockScore 8290 poses480To540 = (406999672 : Int) := by decide +kernel

private theorem host013Part09 : certificate.poseBlockScore 8290 poses540To600 = (251502084 : Int) := by decide +kernel

private theorem host013Part10 : certificate.poseBlockScore 8290 poses600To660 = (-311196214 : Int) := by decide +kernel

private theorem host013Part11 : certificate.poseBlockScore 8290 poses660To720 = (76465882 : Int) := by decide +kernel

private theorem host013_le : certificate.rowScore 8290 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host013Part00, host013Part01, host013Part02, host013Part03, host013Part04, host013Part05, host013Part06, host013Part07, host013Part08, host013Part09, host013Part10, host013Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host014Part00 : certificate.poseBlockScore 624 poses000To060 = (289417272 : Int) := by decide +kernel

private theorem host014Part01 : certificate.poseBlockScore 624 poses060To120 = (380763396 : Int) := by decide +kernel

private theorem host014Part02 : certificate.poseBlockScore 624 poses120To180 = (164716452 : Int) := by decide +kernel

private theorem host014Part03 : certificate.poseBlockScore 624 poses180To240 = (156451416 : Int) := by decide +kernel

private theorem host014Part04 : certificate.poseBlockScore 624 poses240To300 = (164716452 : Int) := by decide +kernel

private theorem host014Part05 : certificate.poseBlockScore 624 poses300To360 = (156451416 : Int) := by decide +kernel

private theorem host014Part06 : certificate.poseBlockScore 624 poses360To420 = (28845800 : Int) := by decide +kernel

private theorem host014Part07 : certificate.poseBlockScore 624 poses420To480 = (292322068 : Int) := by decide +kernel

private theorem host014Part08 : certificate.poseBlockScore 624 poses480To540 = (296679060 : Int) := by decide +kernel

private theorem host014Part09 : certificate.poseBlockScore 624 poses540To600 = (171484452 : Int) := by decide +kernel

private theorem host014Part10 : certificate.poseBlockScore 624 poses600To660 = (289417272 : Int) := by decide +kernel

private theorem host014Part11 : certificate.poseBlockScore 624 poses660To720 = (380763396 : Int) := by decide +kernel

private theorem host014_le : certificate.rowScore 624 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host014Part00, host014Part01, host014Part02, host014Part03, host014Part04, host014Part05, host014Part06, host014Part07, host014Part08, host014Part09, host014Part10, host014Part11,List.sum_cons,List.sum_nil]
  decide +kernel

private theorem host015Part00 : certificate.poseBlockScore 60 poses000To060 = (320110120 : Int) := by decide +kernel

private theorem host015Part01 : certificate.poseBlockScore 60 poses060To120 = (-129089260 : Int) := by decide +kernel

private theorem host015Part02 : certificate.poseBlockScore 60 poses120To180 = (407902372 : Int) := by decide +kernel

private theorem host015Part03 : certificate.poseBlockScore 60 poses180To240 = (332291180 : Int) := by decide +kernel

private theorem host015Part04 : certificate.poseBlockScore 60 poses240To300 = (407902372 : Int) := by decide +kernel

private theorem host015Part05 : certificate.poseBlockScore 60 poses300To360 = (332291180 : Int) := by decide +kernel

private theorem host015Part06 : certificate.poseBlockScore 60 poses360To420 = (414409608 : Int) := by decide +kernel

private theorem host015Part07 : certificate.poseBlockScore 60 poses420To480 = (-47444424 : Int) := by decide +kernel

private theorem host015Part08 : certificate.poseBlockScore 60 poses480To540 = (217611376 : Int) := by decide +kernel

private theorem host015Part09 : certificate.poseBlockScore 60 poses540To600 = (149353808 : Int) := by decide +kernel

private theorem host015Part10 : certificate.poseBlockScore 60 poses600To660 = (217611376 : Int) := by decide +kernel

private theorem host015Part11 : certificate.poseBlockScore 60 poses660To720 = (149353808 : Int) := by decide +kernel

private theorem host015_le : certificate.rowScore 60 ≤ certificate.upper := by
  rw [Certificate.rowScore_eq_poseBlocks]
  simp only [partition,List.map_cons,List.map_nil,host015Part00, host015Part01, host015Part02, host015Part03, host015Part04, host015Part05, host015Part06, host015Part07, host015Part08, host015Part09, host015Part10, host015Part11,List.sum_cons,List.sum_nil]
  decide +kernel

theorem rows008To016_checked : certificate.checkRows [16420, 16412, 24588, 10512, 4680, 8290, 624, 60] = true := by
  apply List.all_eq_true.mpr
  intro mask hm
  apply decide_eq_true
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact host008_le
  · exact host009_le
  · exact host010_le
  · exact host011_le
  · exact host012_le
  · exact host013_le
  · exact host014_le
  · exact host015_le

end Jacobson.Certificate.InducedPentagon
