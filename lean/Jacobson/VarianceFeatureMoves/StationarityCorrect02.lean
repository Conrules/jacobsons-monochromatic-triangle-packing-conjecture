import Jacobson.VarianceFeatureMoves.Routing
import Jacobson.VarianceFeatureMoves.Geometry
import Jacobson.VarianceFeatureMoves.StationarityMatrix02
import Jacobson.VarianceFeatureMoves.StationarityChecks02

namespace Jacobson.Certificate.Stationarity.FeatureGroup02

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open VarianceFeatureMoves

theorem table02_of_representatives (h : RepresentativeValues IntegerTables.table02 NumericalData.group02 CandidateMixedGramData.entry distance2) :
    IntegerTables.table02.Correct NumericalData.group02 CandidateMixedGramData.entry := by
  apply correct_of_representatives IntegerTables.table02 NumericalData.group02 CandidateMixedGramData.entry rfl rfl matrix02 moves2 distance2 _ routing2 h
  intro M hm
  simp only [moves2, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨rfl, rfl, Jacobson.Certificate.Stationarity.FeatureMoveChecks.checked02_0, ⟨false, geometry02_0⟩⟩
  · exact ⟨rfl, rfl, Jacobson.Certificate.Stationarity.FeatureMoveChecks.checked02_1, ⟨true, geometry02_1⟩⟩

#print axioms table02_of_representatives

end Jacobson.Certificate.Stationarity.FeatureGroup02
