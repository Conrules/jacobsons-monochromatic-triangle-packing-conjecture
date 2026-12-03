import Jacobson.CertificateRootedStateTableTransport
import Jacobson.CertificateActiveStateSound
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.StationarityIntegerTables.Tables
import Jacobson.StationarityIntegerMixedStates.Correct00
import Jacobson.StationarityIntegerMixedStates.Correct03

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates.ActiveCore
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem realized00 : NumericalData.group00.Shape ∧ IntegerTables.table00.Correct NumericalData.group00 CandidateMixedGramData.entry :=
  ⟨shape00,table00_correct⟩
theorem realized03 : NumericalData.group03.Shape ∧ IntegerTables.table03.Correct NumericalData.group03 CandidateMixedGramData.entry :=
  ⟨shape03,table03_correct⟩
theorem realized : List.Forall₂ (fun g t => g.Shape ∧ t.Correct g CandidateMixedGramData.entry)
    [NumericalData.group00,NumericalData.group03] [IntegerTables.table00,IntegerTables.table03] := by
  exact .cons realized00 (.cons realized03 (.nil))
#print axioms realized

end Jacobson.Certificate.Stationarity.IntegerMixedStates.ActiveCore
