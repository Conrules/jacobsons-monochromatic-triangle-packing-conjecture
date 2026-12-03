import Jacobson.CertificateRootedStateTableTransport
import Jacobson.CertificateActiveStateSound
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.StationarityIntegerTables.Tables
import Jacobson.StationarityIntegerMixedStates.Active07_00
import Jacobson.StationarityIntegerMixedStates.Active08_00
import Jacobson.StationarityIntegerMixedStates.Active09_00

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates.ActivePart07
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem activeShape07 : NumericalData.group07.Shape := by
  intro f hf
  have h : NumericalData.group07.families.all (fun o =>
    decide (o.1.layout = NumericalData.group07.layout ∧ o.1.rootMask = NumericalData.group07.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal07 : IntegerTables.table07.Correct NumericalData.group07 entry07 := by
  have zero : ∀ i ∈ NumericalData.group07.families.map Prod.snd, ([7,61] : List Nat).contains i = false →
      entry07 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group07, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table07, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_07_00
  · exact ActiveState.values zero active_07_02
  · exact ActiveState.values zero active_07_04
  · exact ActiveState.values zero active_07_06
  · exact ActiveState.values zero active_07_08
  · exact ActiveState.values zero active_07_10
  · exact ActiveState.values zero active_07_12
  · exact ActiveState.values zero active_07_14

private theorem activeCorrect07 : IntegerTables.table07.Correct NumericalData.group07 CandidateMixedGramData.entry := by
  apply activeLocal07.congr_entry
  intro i hi
  simp only [NumericalData.group07,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized07 : NumericalData.group07.Shape ∧ IntegerTables.table07.Correct NumericalData.group07 CandidateMixedGramData.entry :=
  ⟨activeShape07,activeCorrect07⟩
private theorem activeShape08 : NumericalData.group08.Shape := by
  intro f hf
  have h : NumericalData.group08.families.all (fun o =>
    decide (o.1.layout = NumericalData.group08.layout ∧ o.1.rootMask = NumericalData.group08.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal08 : IntegerTables.table08.Correct NumericalData.group08 entry08 := by
  have zero : ∀ i ∈ NumericalData.group08.families.map Prod.snd, ([8,70,71] : List Nat).contains i = false →
      entry08 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group08, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table08, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_08_00
  · exact ActiveState.values zero active_08_02
  · exact ActiveState.values zero active_08_04
  · exact ActiveState.values zero active_08_06
  · exact ActiveState.values zero active_08_08
  · exact ActiveState.values zero active_08_10
  · exact ActiveState.values zero active_08_12
  · exact ActiveState.values zero active_08_14

private theorem activeCorrect08 : IntegerTables.table08.Correct NumericalData.group08 CandidateMixedGramData.entry := by
  apply activeLocal08.congr_entry
  intro i hi
  simp only [NumericalData.group08,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized08 : NumericalData.group08.Shape ∧ IntegerTables.table08.Correct NumericalData.group08 CandidateMixedGramData.entry :=
  ⟨activeShape08,activeCorrect08⟩
private theorem activeShape09 : NumericalData.group09.Shape := by
  intro f hf
  have h : NumericalData.group09.families.all (fun o =>
    decide (o.1.layout = NumericalData.group09.layout ∧ o.1.rootMask = NumericalData.group09.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal09 : IntegerTables.table09.Correct NumericalData.group09 entry09 := by
  have zero : ∀ i ∈ NumericalData.group09.families.map Prod.snd, ([9,74,75,79,80] : List Nat).contains i = false →
      entry09 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group09, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table09, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_09_00
  · exact ActiveState.values zero active_09_02
  · exact ActiveState.values zero active_09_04
  · exact ActiveState.values zero active_09_06
  · exact ActiveState.values zero active_09_08
  · exact ActiveState.values zero active_09_10
  · exact ActiveState.values zero active_09_12
  · exact ActiveState.values zero active_09_14

private theorem activeCorrect09 : IntegerTables.table09.Correct NumericalData.group09 CandidateMixedGramData.entry := by
  apply activeLocal09.congr_entry
  intro i hi
  simp only [NumericalData.group09,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized09 : NumericalData.group09.Shape ∧ IntegerTables.table09.Correct NumericalData.group09 CandidateMixedGramData.entry :=
  ⟨activeShape09,activeCorrect09⟩
#print axioms realized09

end Jacobson.Certificate.Stationarity.IntegerMixedStates.ActivePart07
