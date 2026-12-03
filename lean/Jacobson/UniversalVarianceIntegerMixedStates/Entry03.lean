import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family003.Data

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry03 (g i j : Nat) : Int := match g with
  | 3 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family003.entry i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
