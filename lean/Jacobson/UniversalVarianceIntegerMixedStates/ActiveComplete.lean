import Jacobson.UniversalVarianceIntegerMixedStates.ActiveSupplement
import Jacobson.UniversalVarianceIntegerMixedStates.BulkCorrect01
import Jacobson.UniversalVarianceIntegerMixedStates.ActiveCorrect02

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates.ActiveComplete
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem realized : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g CandidateMixedGramData.entry)
    NumericalData.groups IntegerTables.tables := by
  exact .cons ActiveCore.realized00 (.cons ⟨bulkShape01,bulkCorrect01⟩ (.cons ⟨activeShape02,activeCorrect02⟩ (.cons ActiveCore.realized03 (.cons ActiveCore.realized04 (.cons ActiveCore.realized05 (.cons ActiveSupplement.realized06 (.cons ActiveCore.realized07 (.cons ActiveCore.realized08 (.cons ActiveSupplement.realized09 (.cons ActiveCore.realized10 (.cons ActiveCore.realized11 (.cons ActiveCore.realized12 (.cons ActiveCore.realized13 (.nil))))))))))))))
#print axioms realized

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates.ActiveComplete
