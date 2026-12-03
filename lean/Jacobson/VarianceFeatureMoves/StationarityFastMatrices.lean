import Jacobson.VarianceFeatureMoves.StationarityMatrix01
import Jacobson.VarianceFeatureMoves.StationarityMatrix02
import Jacobson.VarianceFeatureMoves.StationarityFast04
import Jacobson.VarianceFeatureMoves.StationarityFast07
import Jacobson.VarianceFeatureMoves.StationarityFast10
import Jacobson.VarianceFeatureMoves.StationarityFast13

namespace Jacobson.Certificate.Stationarity.FastFeatureMoves
open RootNumerics FeatureSymmetry

theorem matrix00 : symmetricEntries NumericalData.group00 CandidateMixedGramData.entry := FastFeatureGroup00.matrix00
theorem matrix01 : symmetricEntries NumericalData.group01 CandidateMixedGramData.entry := FeatureGroup01.matrix01
theorem matrix02 : symmetricEntries NumericalData.group02 CandidateMixedGramData.entry := FeatureGroup02.matrix02
theorem matrix03 : symmetricEntries NumericalData.group03 CandidateMixedGramData.entry := FastFeatureGroup03.matrix03
theorem matrix04 : symmetricEntries NumericalData.group04 CandidateMixedGramData.entry := FastFeatureGroup04.matrix04
theorem matrix05 : symmetricEntries NumericalData.group05 CandidateMixedGramData.entry := FastFeatureGroup05.matrix05
theorem matrix06 : symmetricEntries NumericalData.group06 CandidateMixedGramData.entry := FastFeatureGroup06.matrix06
theorem matrix07 : symmetricEntries NumericalData.group07 CandidateMixedGramData.entry := FastFeatureGroup07.matrix07
theorem matrix08 : symmetricEntries NumericalData.group08 CandidateMixedGramData.entry := FastFeatureGroup08.matrix08
theorem matrix09 : symmetricEntries NumericalData.group09 CandidateMixedGramData.entry := FastFeatureGroup09.matrix09
theorem matrix10 : symmetricEntries NumericalData.group10 CandidateMixedGramData.entry := FastFeatureGroup10.matrix10
theorem matrix11 : symmetricEntries NumericalData.group11 CandidateMixedGramData.entry := FastFeatureGroup11.matrix11
theorem matrix12 : symmetricEntries NumericalData.group12 CandidateMixedGramData.entry := FastFeatureGroup12.matrix12
theorem matrix13 : symmetricEntries NumericalData.group13 CandidateMixedGramData.entry := FastFeatureGroup13.matrix13
end Jacobson.Certificate.Stationarity.FastFeatureMoves
