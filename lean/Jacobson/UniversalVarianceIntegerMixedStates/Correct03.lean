import Jacobson.CertificateRootedStateTableTransport
import Jacobson.UniversalVarianceIntegerMixedStates.Local03
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem table03_correct : IntegerTables.table03.Correct NumericalData.group03 CandidateMixedGramData.entry := by
  apply local_correct03.congr_entry
  intro i hi
  simp only [NumericalData.group03,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
