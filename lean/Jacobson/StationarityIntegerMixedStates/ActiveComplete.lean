import Jacobson.StationarityIntegerMixedStates.ActiveSupplement
import Jacobson.StationarityIntegerMixedStates.BulkCorrect01
import Jacobson.StationarityIntegerMixedStates.ActiveCorrect02

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates.ActiveComplete
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem realized : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g CandidateMixedGramData.entry)
    NumericalData.groups IntegerTables.tables := by
  exact .cons ActiveCore.realized00 (.cons ⟨bulkShape01,bulkCorrect01⟩ (.cons ⟨activeShape02,activeCorrect02⟩ (.cons ActiveCore.realized03 (.cons ActiveSupplement.realized04 (.cons ActiveSupplement.realized05 (.cons ActiveSupplement.realized06 (.cons ActiveSupplement.realized07 (.cons ActiveSupplement.realized08 (.cons ActiveSupplement.realized09 (.cons ActiveSupplement.realized10 (.cons ActiveSupplement.realized11 (.cons ActiveSupplement.realized12 (.cons ActiveSupplement.realized13 (.nil))))))))))))))
#print axioms realized

end Jacobson.Certificate.Stationarity.IntegerMixedStates.ActiveComplete
