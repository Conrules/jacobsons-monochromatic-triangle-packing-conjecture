import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family008.Data
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data12

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry08 (g i j : Nat) : Int := match g with
  | 8 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family008.entry i j
  | 67 => PackedGram.rankArrayEntry CandidateGramData.rows67 i j
  | 70 => PackedGram.rankArrayEntry CandidateGramData.rows70 i j
  | 71 => PackedGram.rankArrayEntry CandidateGramData.rows71 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
