import Jacobson.StationarityIntegerMixedStates.ActiveCore
import Jacobson.StationarityIntegerMixedStates.ActivePart04
import Jacobson.StationarityIntegerMixedStates.ActivePart07
import Jacobson.StationarityIntegerMixedStates.ActivePart10

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates.ActiveSupplement
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem realized04 : NumericalData.group04.Shape ∧ IntegerTables.table04.Correct NumericalData.group04 CandidateMixedGramData.entry := ActivePart04.realized04
theorem realized05 : NumericalData.group05.Shape ∧ IntegerTables.table05.Correct NumericalData.group05 CandidateMixedGramData.entry := ActivePart04.realized05
theorem realized06 : NumericalData.group06.Shape ∧ IntegerTables.table06.Correct NumericalData.group06 CandidateMixedGramData.entry := ActivePart04.realized06
theorem realized07 : NumericalData.group07.Shape ∧ IntegerTables.table07.Correct NumericalData.group07 CandidateMixedGramData.entry := ActivePart07.realized07
theorem realized08 : NumericalData.group08.Shape ∧ IntegerTables.table08.Correct NumericalData.group08 CandidateMixedGramData.entry := ActivePart07.realized08
theorem realized09 : NumericalData.group09.Shape ∧ IntegerTables.table09.Correct NumericalData.group09 CandidateMixedGramData.entry := ActivePart07.realized09
theorem realized10 : NumericalData.group10.Shape ∧ IntegerTables.table10.Correct NumericalData.group10 CandidateMixedGramData.entry := ActivePart10.realized10
theorem realized11 : NumericalData.group11.Shape ∧ IntegerTables.table11.Correct NumericalData.group11 CandidateMixedGramData.entry := ActivePart10.realized11
theorem realized12 : NumericalData.group12.Shape ∧ IntegerTables.table12.Correct NumericalData.group12 CandidateMixedGramData.entry := ActivePart10.realized12
theorem realized13 : NumericalData.group13.Shape ∧ IntegerTables.table13.Correct NumericalData.group13 CandidateMixedGramData.entry := ActivePart10.realized13
theorem realized : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g CandidateMixedGramData.entry)
    [NumericalData.group00,NumericalData.group03,NumericalData.group04,NumericalData.group05,NumericalData.group06,NumericalData.group07,NumericalData.group08,NumericalData.group09,NumericalData.group10,NumericalData.group11,NumericalData.group12,NumericalData.group13] [IntegerTables.table00,IntegerTables.table03,IntegerTables.table04,IntegerTables.table05,IntegerTables.table06,IntegerTables.table07,IntegerTables.table08,IntegerTables.table09,IntegerTables.table10,IntegerTables.table11,IntegerTables.table12,IntegerTables.table13] := by
  exact .cons ActiveCore.realized00 (.cons ActiveCore.realized03 (.cons realized04 (.cons realized05 (.cons realized06 (.cons realized07 (.cons realized08 (.cons realized09 (.cons realized10 (.cons realized11 (.cons realized12 (.cons realized13 (.nil))))))))))))
#print axioms realized

end Jacobson.Certificate.Stationarity.IntegerMixedStates.ActiveSupplement
