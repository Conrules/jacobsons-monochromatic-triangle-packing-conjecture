import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family011.Data
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data12

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry11 (g i j : Nat) : Int := match g with
  | 11 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family011.entry i j
  | 96 => PackedGram.rankArrayEntry CandidateGramData.rows96 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
