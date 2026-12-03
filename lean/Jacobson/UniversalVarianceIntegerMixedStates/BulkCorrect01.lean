import Jacobson.UniversalVarianceRepresentativeChecks.BulkValues01
import Jacobson.VarianceFeatureMoves.UniversalVarianceCorrect01

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem bulkShape01 : NumericalData.group01.Shape := by
  intro f hf
  have h : NumericalData.group01.families.all (fun o =>
    decide (o.1.layout = NumericalData.group01.layout ∧ o.1.rootMask = NumericalData.group01.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)

theorem bulkCorrect01 : IntegerTables.table01.Correct NumericalData.group01 CandidateMixedGramData.entry :=
  FeatureGroup01.table01_of_representatives RepresentativeChecks.Bulk01.representativeValues01
#print axioms bulkCorrect01

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
