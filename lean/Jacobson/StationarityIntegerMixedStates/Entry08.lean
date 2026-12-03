import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateStationarityCandidateFastGram.Family008.Data
import Jacobson.CertificateStationarityCandidateGramParts.Data12

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry08 (g i j : Nat) : Int := match g with
  | 8 => Jacobson.Certificate.Stationarity.CandidateFastGram.Family008.entry i j
  | 70 => PackedGram.rankArrayEntry CandidateGramData.rows70 i j
  | 71 => PackedGram.rankArrayEntry CandidateGramData.rows71 i j
  | _ => 0

end Jacobson.Certificate.Stationarity.IntegerMixedStates
