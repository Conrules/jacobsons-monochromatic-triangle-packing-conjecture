import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family010.Data
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data12

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry10 (g i j : Nat) : Int := match g with
  | 10 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family010.entry i j
  | 90 => PackedGram.rankArrayEntry CandidateGramData.rows90 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
