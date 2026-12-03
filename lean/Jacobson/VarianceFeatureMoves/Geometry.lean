import Jacobson.VarianceFeatureMoves.Moves

namespace Jacobson.Certificate.VarianceFeatureMoves

open RootNumerics FeatureSymmetry
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem geometry00_0 : checkGroup move0_0 UniversalVariance.NumericalData.group00 false = true := by decide +kernel
theorem geometry00_1 : checkGroup move0_1 UniversalVariance.NumericalData.group00 false = true := by decide +kernel
theorem geometry00_2 : checkGroup move0_2 UniversalVariance.NumericalData.group00 true = true := by decide +kernel
theorem geometry01_0 : checkGroup move2_0 UniversalVariance.NumericalData.group01 false = true := by decide +kernel
theorem geometry01_1 : checkGroup move2_1 UniversalVariance.NumericalData.group01 true = true := by decide +kernel
theorem geometry02_0 : checkGroup move2_0 UniversalVariance.NumericalData.group02 false = true := by decide +kernel
theorem geometry02_1 : checkGroup move2_1 UniversalVariance.NumericalData.group02 true = true := by decide +kernel
theorem geometry03_0 : checkGroup move4_0 UniversalVariance.NumericalData.group03 true = true := by decide +kernel
theorem geometry04_0 : checkGroup move4_0 UniversalVariance.NumericalData.group04 true = true := by decide +kernel
theorem geometry05_0 : checkGroup move4_0 UniversalVariance.NumericalData.group05 true = true := by decide +kernel
theorem geometry06_0 : checkGroup move4_0 UniversalVariance.NumericalData.group06 true = true := by decide +kernel
theorem geometry07_0 : checkGroup move4_0 UniversalVariance.NumericalData.group07 true = true := by decide +kernel
theorem geometry08_0 : checkGroup move4_0 UniversalVariance.NumericalData.group08 true = true := by decide +kernel
theorem geometry09_0 : checkGroup move4_0 UniversalVariance.NumericalData.group09 true = true := by decide +kernel
theorem geometry10_0 : checkGroup move4_0 UniversalVariance.NumericalData.group10 true = true := by decide +kernel
theorem geometry11_0 : checkGroup move4_0 UniversalVariance.NumericalData.group11 true = true := by decide +kernel
theorem geometry12_0 : checkGroup move4_0 UniversalVariance.NumericalData.group12 true = true := by decide +kernel
theorem geometry13_0 : checkGroup move4_0 UniversalVariance.NumericalData.group13 true = true := by decide +kernel
#print axioms geometry13_0

end Jacobson.Certificate.VarianceFeatureMoves
