import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data00

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry00 (g i j : Nat) : Int := match g with
  | 0 => PackedGram.rankArrayEntry CandidateGramData.rows0 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
