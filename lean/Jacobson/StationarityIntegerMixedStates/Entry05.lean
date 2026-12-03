import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateStationarityCandidateFastGram.Family005.Data
import Jacobson.CertificateStationarityCandidateGramParts.Data12

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry05 (g i j : Nat) : Int := match g with
  | 5 => Jacobson.Certificate.Stationarity.CandidateFastGram.Family005.entry i j
  | 42 => PackedGram.rankArrayEntry CandidateGramData.rows42 i j
  | 50 => PackedGram.rankArrayEntry CandidateGramData.rows50 i j
  | _ => 0

end Jacobson.Certificate.Stationarity.IntegerMixedStates
