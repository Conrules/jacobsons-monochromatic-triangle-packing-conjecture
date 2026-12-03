import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateStationarityCandidateFastGram.Family009.Data
import Jacobson.CertificateStationarityCandidateGramParts.Data12

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry09 (g i j : Nat) : Int := match g with
  | 9 => Jacobson.Certificate.Stationarity.CandidateFastGram.Family009.entry i j
  | 74 => PackedGram.rankArrayEntry CandidateGramData.rows74 i j
  | 75 => PackedGram.rankArrayEntry CandidateGramData.rows75 i j
  | 79 => PackedGram.rankArrayEntry CandidateGramData.rows79 i j
  | 80 => PackedGram.rankArrayEntry CandidateGramData.rows80 i j
  | _ => 0

end Jacobson.Certificate.Stationarity.IntegerMixedStates
