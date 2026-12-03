import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family012.Data
import Jacobson.CertificateUniversalVarianceCandidateGramParts.Data12

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry12 (g i j : Nat) : Int := match g with
  | 12 => Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family012.entry i j
  | 105 => PackedGram.rankArrayEntry CandidateGramData.rows105 i j
  | 106 => PackedGram.rankArrayEntry CandidateGramData.rows106 i j
  | 107 => PackedGram.rankArrayEntry CandidateGramData.rows107 i j
  | _ => 0

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
