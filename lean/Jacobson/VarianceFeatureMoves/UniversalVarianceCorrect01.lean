import Jacobson.VarianceFeatureMoves.Routing
import Jacobson.VarianceFeatureMoves.Geometry
import Jacobson.VarianceFeatureMoves.UniversalVarianceMatrix01
import Jacobson.VarianceFeatureMoves.UniversalVarianceChecks01

namespace Jacobson.Certificate.UniversalVariance.FeatureGroup01

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

open VarianceFeatureMoves

theorem table01_of_representatives (h : RepresentativeValues IntegerTables.table01 NumericalData.group01 CandidateMixedGramData.entry distance2) :
    IntegerTables.table01.Correct NumericalData.group01 CandidateMixedGramData.entry := by
  apply correct_of_representatives IntegerTables.table01 NumericalData.group01 CandidateMixedGramData.entry rfl rfl matrix01 moves2 distance2 _ routing2 h
  intro M hm
  simp only [moves2, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨rfl, rfl, Jacobson.Certificate.UniversalVariance.FeatureMoveChecks.checked01_0, ⟨false, geometry01_0⟩⟩
  · exact ⟨rfl, rfl, Jacobson.Certificate.UniversalVariance.FeatureMoveChecks.checked01_1, ⟨true, geometry01_1⟩⟩

#print axioms table01_of_representatives

end Jacobson.Certificate.UniversalVariance.FeatureGroup01
