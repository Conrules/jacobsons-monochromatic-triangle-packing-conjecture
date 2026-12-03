import Jacobson.CertificateRootedStateTableTransport
import Jacobson.UniversalVarianceIntegerMixedStates.Local05
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem table05_correct : IntegerTables.table05.Correct NumericalData.group05 CandidateMixedGramData.entry := by
  apply local_correct05.congr_entry
  intro i hi
  simp only [NumericalData.group05,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
