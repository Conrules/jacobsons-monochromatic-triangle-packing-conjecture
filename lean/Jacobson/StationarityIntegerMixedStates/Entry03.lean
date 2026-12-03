import Jacobson.CertificateRootedNumerics
import Jacobson.CertificateGramRankArrayKernel
import Jacobson.CertificateStationarityCandidateFastGram.Family003.Data

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def entry03 (g i j : Nat) : Int := match g with
  | 3 => Jacobson.Certificate.Stationarity.CandidateFastGram.Family003.entry i j
  | _ => 0

end Jacobson.Certificate.Stationarity.IntegerMixedStates
