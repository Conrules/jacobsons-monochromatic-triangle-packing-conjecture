import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family013.Data

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry13 (g i j : Nat) : Int := match g with
  | 13 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family013.entry i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
