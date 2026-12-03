import Jacobson.StationarityRepresentativeChecks.BulkValues02
import Jacobson.VarianceFeatureMoves.StationarityCorrect02

namespace Jacobson.Certificate.Stationarity.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem bulkShape02 : NumericalData.group02.Shape := by
  intro f hf
  have h : NumericalData.group02.families.all (fun o =>
    decide (o.1.layout = NumericalData.group02.layout ∧ o.1.rootMask = NumericalData.group02.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

theorem bulkCorrect02 : IntegerTables.table02.Correct NumericalData.group02 CandidateMixedGramData.entry :=
  FeatureGroup02.table02_of_representatives RepresentativeChecks.Bulk02.representativeValues02
#print axioms bulkCorrect02

end Jacobson.Certificate.Stationarity.IntegerMixedStates
