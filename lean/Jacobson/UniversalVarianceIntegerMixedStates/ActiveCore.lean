import Jacobson.CertificateRootedStateTableTransport
import Jacobson.CertificateActiveStateSound
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData
import Jacobson.UniversalVarianceIntegerTables.Tables
import Jacobson.UniversalVarianceIntegerMixedStates.Correct00
import Jacobson.UniversalVarianceIntegerMixedStates.Correct03
import Jacobson.UniversalVarianceIntegerMixedStates.Correct04
import Jacobson.UniversalVarianceIntegerMixedStates.Correct05
import Jacobson.UniversalVarianceIntegerMixedStates.Correct07
import Jacobson.UniversalVarianceIntegerMixedStates.Active08_00
import Jacobson.UniversalVarianceIntegerMixedStates.Active10_00
import Jacobson.UniversalVarianceIntegerMixedStates.Active11_00
import Jacobson.UniversalVarianceIntegerMixedStates.Active12_00
import Jacobson.UniversalVarianceIntegerMixedStates.Active13_00

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates.ActiveCore
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem realized00 : NumericalData.group00.Shape ∧ IntegerTables.table00.Correct NumericalData.group00 CandidateMixedGramData.entry :=
  ⟨shape00,table00_correct⟩
theorem realized03 : NumericalData.group03.Shape ∧ IntegerTables.table03.Correct NumericalData.group03 CandidateMixedGramData.entry :=
  ⟨shape03,table03_correct⟩
theorem realized04 : NumericalData.group04.Shape ∧ IntegerTables.table04.Correct NumericalData.group04 CandidateMixedGramData.entry :=
  ⟨shape04,table04_correct⟩
theorem realized05 : NumericalData.group05.Shape ∧ IntegerTables.table05.Correct NumericalData.group05 CandidateMixedGramData.entry :=
  ⟨shape05,table05_correct⟩
theorem realized07 : NumericalData.group07.Shape ∧ IntegerTables.table07.Correct NumericalData.group07 CandidateMixedGramData.entry :=
  ⟨shape07,table07_correct⟩
private theorem activeShape08 : NumericalData.group08.Shape := by
  intro f hf
  have h : NumericalData.group08.families.all (fun o =>
    decide (o.1.layout = NumericalData.group08.layout ∧ o.1.rootMask = NumericalData.group08.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
private theorem activeLocal08 : IntegerTables.table08.Correct NumericalData.group08 entry08 := by
  have zero : ∀ i ∈ NumericalData.group08.families.map Prod.snd, ([8,67,70,71] : List Nat).contains i = false →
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
  have zero : ∀ i ∈ NumericalData.group11.families.map Prod.snd, ([11,96] : List Nat).contains i = false →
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
theorem realized : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g CandidateMixedGramData.entry)
    [NumericalData.group00,NumericalData.group03,NumericalData.group04,NumericalData.group05,NumericalData.group07,NumericalData.group08,NumericalData.group10,NumericalData.group11,NumericalData.group12,NumericalData.group13] [IntegerTables.table00,IntegerTables.table03,IntegerTables.table04,IntegerTables.table05,IntegerTables.table07,IntegerTables.table08,IntegerTables.table10,IntegerTables.table11,IntegerTables.table12,IntegerTables.table13] := by
  exact .cons realized00 (.cons realized03 (.cons realized04 (.cons realized05 (.cons realized07 (.cons realized08 (.cons realized10 (.cons realized11 (.cons realized12 (.cons realized13 (.nil))))))))))
#print axioms realized

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates.ActiveCore
