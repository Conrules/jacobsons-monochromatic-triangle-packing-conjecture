import Jacobson.CertificateStationarityConditionChargeData

/-! Exact arithmetic for the checked box bound on the remaining conditional
rows of the Stationarity certificate. -/
namespace Jacobson.Certificate.Stationarity.ConditionCharge

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_checked : SourceChecked := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel

#print axioms source_checked

end Jacobson.Certificate.Stationarity.ConditionCharge
