import Jacobson.StationarityRepresentativeChecks.Bulk02
import Jacobson.VarianceFeatureMoves.Routing
import Jacobson.CertificateRepresentativeCells
import Jacobson.CertificateStationarityCandidateMixedGramData
import Jacobson.StationarityIntegerTables.Tables

namespace Jacobson.Certificate.Stationarity.RepresentativeChecks.Bulk02
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
theorem orbitChecked02 : ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 VarianceFeatureMoves.representatives2 = true := by
  change ActiveIndex.checkPairs NumericalData.group02 isolatedTable02 [2] order02 entry02 (batch02_000 ++ batch02_036 ++ batch02_072 ++ batch02_108 ++ batch02_144 ++ batch02_180) = true
  simp only [ActiveIndex.checkPairs_append,Bool.and_self,batch02_000_checked,batch02_036_checked,batch02_072_checked,batch02_108_checked,batch02_144_checked,batch02_180_checked]
theorem representativeValues02 : FeatureSymmetry.RepresentativeValues IntegerTables.table02 NumericalData.group02 CandidateMixedGramData.entry VarianceFeatureMoves.distance2 := by
  intro l hl r hr hz w
  have zero : ∀ i ∈ NumericalData.group02.families.map Prod.snd, ([2] : List Nat).contains i = false →
      entry02 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group02, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  have perm : order02.Perm (List.range order02.length) := by decide +kernel
  have same : ∀ i ∈ NumericalData.group02.families.map Prod.snd, entry02 i = CandidateMixedGramData.entry i := by
    intro i hi
    simp only [NumericalData.group02,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  rw [← Group.atCodes_congr_entry (group := NumericalData.group02) same]
  exact ActiveIndex.checked_pair zero perm orbitChecked02 l r (VarianceFeatureMoves.mem_representatives2 hl hr hz) w
#print axioms representativeValues02

end Jacobson.Certificate.Stationarity.RepresentativeChecks.Bulk02
