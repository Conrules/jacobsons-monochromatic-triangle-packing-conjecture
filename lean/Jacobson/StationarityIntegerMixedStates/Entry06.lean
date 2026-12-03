import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateStationarityCandidateFastGram.Family006.Data
import Jacobson.CertificateStationarityCandidateGramParts.Data12

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry06 (g i j : Nat) : Int := match g with
  | 6 => Jacobson.Certificate.Stationarity.CandidateFastGram.Family006.entry i j
  | 56 => PackedGram.rankArrayEntry CandidateGramData.rows56 i j
  | _ => 0

end Jacobson.Certificate.Stationarity.IntegerMixedStates
