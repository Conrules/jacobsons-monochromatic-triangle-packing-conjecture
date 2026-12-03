import Jacobson.CertificateRootedStateTableTransport
import Jacobson.UniversalVarianceIntegerMixedStates.Local07
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem table07_correct : IntegerTables.table07.Correct NumericalData.group07 CandidateMixedGramData.entry := by
  apply local_correct07.congr_entry
  intro i hi
  simp only [NumericalData.group07,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
