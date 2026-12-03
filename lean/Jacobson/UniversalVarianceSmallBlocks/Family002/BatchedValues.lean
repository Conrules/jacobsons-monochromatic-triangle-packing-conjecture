import Jacobson.UniversalVarianceSmallBlocks.Family002.CellValue
import Jacobson.UniversalVarianceSmallBlocks.Family002.Bundle000
import Jacobson.UniversalVarianceSmallBlocks.Family002.Bundle042
import Jacobson.UniversalVarianceSmallBlocks.Family002.Bundle084
import Jacobson.UniversalVarianceSmallBlocks.Family002.Bundle126
import Jacobson.UniversalVarianceSmallBlocks.Family002.Bundle168
import Jacobson.VarianceFeatureMoves.Routing
import Jacobson.CertificateFlagRepresentativeValues
import Jacobson.CertificateActiveIndexSound

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates Jacobson.Certificate.VarianceFeatureMoves
theorem all_points : representatives2.all represents = true := by
  change (points000 ++ points006 ++ points012 ++ points018 ++ points024 ++ points030 ++ points036 ++ points042 ++ points048 ++ points054 ++ points060 ++ points066 ++ points072 ++ points078 ++ points084 ++ points090 ++ points096 ++ points102 ++ points108 ++ points114 ++ points120 ++ points126 ++ points132 ++ points138 ++ points144 ++ points150 ++ points156 ++ points162 ++ points168 ++ points174 ++ points180 ++ points186 ++ points192 ++ points198 ++ points204).all represents = true
  simp only [List.all_append,Bool.and_self,part000,part006,part012,part018,part024,part030,part036,part042,part048,part054,part060,part066,part072,part078,part084,part090,part096,part102,part108,part114,part120,part126,part132,part138,part144,part150,part156,part162,part168,part174,part180,part186,part192,part198,part204]
theorem representative_values : FeatureSymmetry.RepresentativeValues IntegerTables.table02 NumericalData.group02 entry02 distance2 := by
  intro l hl r hr hz w
  have member := mem_representatives2 (l := l) (r := r) (by exact hl) (by exact hr) hz
  have verified := List.all_eq_true.mp all_points (l,r) member
  exact represents_value verified w
#print axioms representative_values

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002.Batched
