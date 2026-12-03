import Jacobson.CertificateRootedStateTableTransport
import Jacobson.CertificateActiveStateSound
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.StationarityIntegerTables.Tables
import Jacobson.StationarityIntegerMixedStates.Active04_00
import Jacobson.StationarityIntegerMixedStates.Active05_00
import Jacobson.StationarityIntegerMixedStates.Active06_00

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates.ActivePart04
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem activeShape04 : NumericalData.group04.Shape := by
  intro f hf
  have h : NumericalData.group04.families.all (fun o =>
    decide (o.1.layout = NumericalData.group04.layout ∧ o.1.rootMask = NumericalData.group04.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal04 : IntegerTables.table04.Correct NumericalData.group04 entry04 := by
  have zero : ∀ i ∈ NumericalData.group04.families.map Prod.snd, ([4,28,30,32,34,39] : List Nat).contains i = false →
      entry04 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group04, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table04, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_04_00
  · exact ActiveState.values zero active_04_02
  · exact ActiveState.values zero active_04_04
  · exact ActiveState.values zero active_04_06
  · exact ActiveState.values zero active_04_08
  · exact ActiveState.values zero active_04_10
  · exact ActiveState.values zero active_04_12
  · exact ActiveState.values zero active_04_14

private theorem activeCorrect04 : IntegerTables.table04.Correct NumericalData.group04 CandidateMixedGramData.entry := by
  apply activeLocal04.congr_entry
  intro i hi
  simp only [NumericalData.group04,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized04 : NumericalData.group04.Shape ∧ IntegerTables.table04.Correct NumericalData.group04 CandidateMixedGramData.entry :=
  ⟨activeShape04,activeCorrect04⟩
private theorem activeShape05 : NumericalData.group05.Shape := by
  intro f hf
  have h : NumericalData.group05.families.all (fun o =>
    decide (o.1.layout = NumericalData.group05.layout ∧ o.1.rootMask = NumericalData.group05.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal05 : IntegerTables.table05.Correct NumericalData.group05 entry05 := by
  have zero : ∀ i ∈ NumericalData.group05.families.map Prod.snd, ([5,42,50] : List Nat).contains i = false →
      entry05 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group05, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table05, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_05_00
  · exact ActiveState.values zero active_05_02
  · exact ActiveState.values zero active_05_04
  · exact ActiveState.values zero active_05_06
  · exact ActiveState.values zero active_05_08
  · exact ActiveState.values zero active_05_10
  · exact ActiveState.values zero active_05_12
  · exact ActiveState.values zero active_05_14

private theorem activeCorrect05 : IntegerTables.table05.Correct NumericalData.group05 CandidateMixedGramData.entry := by
  apply activeLocal05.congr_entry
  intro i hi
  simp only [NumericalData.group05,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized05 : NumericalData.group05.Shape ∧ IntegerTables.table05.Correct NumericalData.group05 CandidateMixedGramData.entry :=
  ⟨activeShape05,activeCorrect05⟩
private theorem activeShape06 : NumericalData.group06.Shape := by
  intro f hf
  have h : NumericalData.group06.families.all (fun o =>
    decide (o.1.layout = NumericalData.group06.layout ∧ o.1.rootMask = NumericalData.group06.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal06 : IntegerTables.table06.Correct NumericalData.group06 entry06 := by
  have zero : ∀ i ∈ NumericalData.group06.families.map Prod.snd, ([6,56] : List Nat).contains i = false →
      entry06 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group06, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  apply StateTable.correct_of_window_values _ _ _ rfl rfl (by decide +kernel)
  intro w hw
  simp only [IntegerTables.table06, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ActiveState.values zero active_06_00
  · exact ActiveState.values zero active_06_02
  · exact ActiveState.values zero active_06_04
  · exact ActiveState.values zero active_06_06
  · exact ActiveState.values zero active_06_08
  · exact ActiveState.values zero active_06_10
  · exact ActiveState.values zero active_06_12
  · exact ActiveState.values zero active_06_14

private theorem activeCorrect06 : IntegerTables.table06.Correct NumericalData.group06 CandidateMixedGramData.entry := by
  apply activeLocal06.congr_entry
  intro i hi
  simp only [NumericalData.group06,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem realized06 : NumericalData.group06.Shape ∧ IntegerTables.table06.Correct NumericalData.group06 CandidateMixedGramData.entry :=
  ⟨activeShape06,activeCorrect06⟩
#print axioms realized06

end Jacobson.Certificate.Stationarity.IntegerMixedStates.ActivePart04
