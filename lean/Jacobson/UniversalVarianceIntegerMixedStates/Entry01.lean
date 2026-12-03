import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family001.Data
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data12

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry01 (g i j : Nat) : Int := match g with
  | 1 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family001.entry i j
  | 16 => PackedGram.rankArrayEntry CandidateGramData.rows16 i j
  | 17 => PackedGram.rankArrayEntry CandidateGramData.rows17 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
