import Jacobson.CertificateGramSurfaceSymmetry
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family002.Proof

namespace Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002
open PackedGram
set_option maxHeartbeats 1000000
theorem packedSurfaceSymmetric (i j : Fin 124) : entry i.val j.val = entry j.val i.val :=
  checked.symmetricEntry coefficients entry (by unfold coefficients base; rfl) entry_eq i j
#print axioms packedSurfaceSymmetric
end Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002
