import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family004.Data
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data12

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry04 (g i j : Nat) : Int := match g with
  | 4 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family004.entry i j
  | 28 => PackedGram.rankArrayEntry CandidateGramData.rows28 i j
  | 30 => PackedGram.rankArrayEntry CandidateGramData.rows30 i j
  | 32 => PackedGram.rankArrayEntry CandidateGramData.rows32 i j
  | 34 => PackedGram.rankArrayEntry CandidateGramData.rows34 i j
  | 39 => PackedGram.rankArrayEntry CandidateGramData.rows39 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
