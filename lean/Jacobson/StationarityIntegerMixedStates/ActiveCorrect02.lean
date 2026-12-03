import Jacobson.StationarityIntegerMixedStates.BulkCorrect02

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem activeShape02 : NumericalData.group02.Shape := bulkShape02
theorem activeCorrect02 : IntegerTables.table02.Correct NumericalData.group02 CandidateMixedGramData.entry := bulkCorrect02
#print axioms activeCorrect02

end Jacobson.Certificate.Stationarity.IntegerMixedStates
