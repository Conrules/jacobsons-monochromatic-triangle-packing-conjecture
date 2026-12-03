import Jacobson.CertificateRootedStateTableTransport
import Jacobson.CertificateActiveStateSound
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.StationarityIntegerTables.Tables
import Jacobson.StationarityIntegerMixedStates.Active10_00
import Jacobson.StationarityIntegerMixedStates.Active11_00
import Jacobson.StationarityIntegerMixedStates.Active12_00
import Jacobson.StationarityIntegerMixedStates.Active13_00

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates.ActivePart10
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem activeShape10 : NumericalData.group10.Shape := by
  intro f hf
  have h : NumericalData.group10.families.all (fun o =>
    decide (o.1.layout = NumericalData.group10.layout ∧ o.1.rootMask = NumericalData.group10.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal10 : IntegerTables.table10.Correct NumericalData.group10 entry10 := by
  have zero : ∀ i ∈ NumericalData.group10.families.map Prod.snd, ([10,90] : List Nat).contains i = false →
      entry10 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group10, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table10, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_10_00
  · exact ActiveState.values zero active_10_02
  · exact ActiveState.values zero active_10_04
  · exact ActiveState.values zero active_10_06
  · exact ActiveState.values zero active_10_08
  · exact ActiveState.values zero active_10_10
  · exact ActiveState.values zero active_10_12
  · exact ActiveState.values zero active_10_14

private theorem activeCorrect10 : IntegerTables.table10.Correct NumericalData.group10 CandidateMixedGramData.entry := by
  apply activeLocal10.congr_entry
  intro i hi
  simp only [NumericalData.group10,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized10 : NumericalData.group10.Shape ∧ IntegerTables.table10.Correct NumericalData.group10 CandidateMixedGramData.entry :=
  ⟨activeShape10,activeCorrect10⟩
private theorem activeShape11 : NumericalData.group11.Shape := by
  intro f hf
  have h : NumericalData.group11.families.all (fun o =>
    decide (o.1.layout = NumericalData.group11.layout ∧ o.1.rootMask = NumericalData.group11.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal11 : IntegerTables.table11.Correct NumericalData.group11 entry11 := by
  have zero : ∀ i ∈ NumericalData.group11.families.map Prod.snd, ([11] : List Nat).contains i = false →
      entry11 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group11, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table11, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_11_00
  · exact ActiveState.values zero active_11_02
  · exact ActiveState.values zero active_11_04
  · exact ActiveState.values zero active_11_06
  · exact ActiveState.values zero active_11_08
  · exact ActiveState.values zero active_11_10
  · exact ActiveState.values zero active_11_12
  · exact ActiveState.values zero active_11_14

private theorem activeCorrect11 : IntegerTables.table11.Correct NumericalData.group11 CandidateMixedGramData.entry := by
  apply activeLocal11.congr_entry
  intro i hi
  simp only [NumericalData.group11,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized11 : NumericalData.group11.Shape ∧ IntegerTables.table11.Correct NumericalData.group11 CandidateMixedGramData.entry :=
  ⟨activeShape11,activeCorrect11⟩
private theorem activeShape12 : NumericalData.group12.Shape := by
  intro f hf
  have h : NumericalData.group12.families.all (fun o =>
    decide (o.1.layout = NumericalData.group12.layout ∧ o.1.rootMask = NumericalData.group12.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal12 : IntegerTables.table12.Correct NumericalData.group12 entry12 := by
  have zero : ∀ i ∈ NumericalData.group12.families.map Prod.snd, ([12,105,106,107] : List Nat).contains i = false →
      entry12 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group12, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table12, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_12_00
  · exact ActiveState.values zero active_12_02
  · exact ActiveState.values zero active_12_04
  · exact ActiveState.values zero active_12_06
  · exact ActiveState.values zero active_12_08
  · exact ActiveState.values zero active_12_10
  · exact ActiveState.values zero active_12_12
  · exact ActiveState.values zero active_12_14

private theorem activeCorrect12 : IntegerTables.table12.Correct NumericalData.group12 CandidateMixedGramData.entry := by
  apply activeLocal12.congr_entry
  intro i hi
  simp only [NumericalData.group12,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized12 : NumericalData.group12.Shape ∧ IntegerTables.table12.Correct NumericalData.group12 CandidateMixedGramData.entry :=
  ⟨activeShape12,activeCorrect12⟩
private theorem activeShape13 : NumericalData.group13.Shape := by
  intro f hf
  have h : NumericalData.group13.families.all (fun o =>
    decide (o.1.layout = NumericalData.group13.layout ∧ o.1.rootMask = NumericalData.group13.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal13 : IntegerTables.table13.Correct NumericalData.group13 entry13 := by
  have zero : ∀ i ∈ NumericalData.group13.families.map Prod.snd, ([13] : List Nat).contains i = false →
      entry13 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group13, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table13, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_13_00
  · exact ActiveState.values zero active_13_02
  · exact ActiveState.values zero active_13_04
  · exact ActiveState.values zero active_13_06
  · exact ActiveState.values zero active_13_08
  · exact ActiveState.values zero active_13_10
  · exact ActiveState.values zero active_13_12
  · exact ActiveState.values zero active_13_14

private theorem activeCorrect13 : IntegerTables.table13.Correct NumericalData.group13 CandidateMixedGramData.entry := by
  apply activeLocal13.congr_entry
  intro i hi
  simp only [NumericalData.group13,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized13 : NumericalData.group13.Shape ∧ IntegerTables.table13.Correct NumericalData.group13 CandidateMixedGramData.entry :=
  ⟨activeShape13,activeCorrect13⟩

#print axioms realized13

end Jacobson.Certificate.Stationarity.IntegerMixedStates.ActivePart10
