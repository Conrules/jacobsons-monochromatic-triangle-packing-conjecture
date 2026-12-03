import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateStationarityCandidateFastGram.Family007.Data
import Jacobson.CertificateStationarityCandidateGramParts.Data12

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry07 (g i j : Nat) : Int := match g with
  | 7 => Jacobson.Certificate.Stationarity.CandidateFastGram.Family007.entry i j
  | 61 => PackedGram.rankArrayEntry CandidateGramData.rows61 i j
  | _ => 0

end Jacobson.Certificate.Stationarity.IntegerMixedStates
