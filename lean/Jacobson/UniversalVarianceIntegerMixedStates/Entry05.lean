import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family005.Data
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data12

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry05 (g i j : Nat) : Int := match g with
  | 5 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family005.entry i j
  | 41 => PackedGram.rankArrayEntry CandidateGramData.rows41 i j
  | 42 => PackedGram.rankArrayEntry CandidateGramData.rows42 i j
  | 44 => PackedGram.rankArrayEntry CandidateGramData.rows44 i j
  | 45 => PackedGram.rankArrayEntry CandidateGramData.rows45 i j
  | 50 => PackedGram.rankArrayEntry CandidateGramData.rows50 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
