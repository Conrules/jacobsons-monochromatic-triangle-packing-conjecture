import Jacobson.UniversalVarianceRepresentativeChecks.Bulk01
import Jacobson.VarianceFeatureMoves.Routing
import Jacobson.CertificateRepresentativeCells
import Jacobson.CertificateUniversalVarianceCandidateMixedGramData
import Jacobson.UniversalVarianceIntegerTables.Tables

namespace Jacobson.Certificate.UniversalVariance.RepresentativeChecks.Bulk01
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
theorem orbitChecked01 : ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 VarianceFeatureMoves.representatives2 = true := by
  change ActiveIndex.checkPairs NumericalData.group01 isolatedTable01 [1,16,17] order01 entry01 (batch01_000 ++ batch01_036 ++ batch01_072 ++ batch01_108 ++ batch01_144 ++ batch01_180) = true
  simp only [ActiveIndex.checkPairs_append,Bool.and_self,batch01_000_checked,batch01_036_checked,batch01_072_checked,batch01_108_checked,batch01_144_checked,batch01_180_checked]
theorem representativeValues01 : FeatureSymmetry.RepresentativeValues IntegerTables.table01 NumericalData.group01 CandidateMixedGramData.entry VarianceFeatureMoves.distance2 := by
  intro l hl r hr hz w
  have zero : ∀ i ∈ NumericalData.group01.families.map Prod.snd, ([1,16,17] : List Nat).contains i = false →
      entry01 i = fun _ _ => 0 := by
    intro i hi off
    simp only [NumericalData.group01, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> first | rfl | contradiction
  have perm : order01.Perm (List.range order01.length) := by decide +kernel
  have same : ∀ i ∈ NumericalData.group01.families.map Prod.snd, entry01 i = CandidateMixedGramData.entry i := by
    intro i hi
    simp only [NumericalData.group01,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  rw [← Group.atCodes_congr_entry (group := NumericalData.group01) same]
  exact ActiveIndex.checked_pair zero perm orbitChecked01 l r (VarianceFeatureMoves.mem_representatives2 hl hr hz) w
#print axioms representativeValues01

end Jacobson.Certificate.UniversalVariance.RepresentativeChecks.Bulk01
