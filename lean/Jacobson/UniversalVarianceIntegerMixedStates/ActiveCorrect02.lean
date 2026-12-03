import Jacobson.UniversalVarianceSmallBlocks.Family002.BatchedValues
import Jacobson.VarianceFeatureMoves.UniversalVarianceCorrect02
import Jacobson.CertificateRootedStateComparisonSound

namespace Jacobson.Certificate.UniversalVariance.IntegerMixedStates
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem activeShape02 : NumericalData.group02.Shape := by
  intro f hf
  have h : NumericalData.group02.families.all (fun o =>
    decide (o.1.layout = NumericalData.group02.layout ∧ o.1.rootMask = NumericalData.group02.rootMask)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h f hf)
theorem activeCorrect02 : IntegerTables.table02.Correct NumericalData.group02 CandidateMixedGramData.entry := by
  apply FeatureGroup02.table02_of_representatives
  intro l hl r hr hz w
  have same : ∀ i ∈ NumericalData.group02.families.map Prod.snd, entry02 i = CandidateMixedGramData.entry i := by
    intro i hi
    simp only [NumericalData.group02,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  rw [← Group.atCodes_congr_entry same l r]
  exact SmallBlocks.Family002.Batched.representative_values l hl r hr hz w
#print axioms activeCorrect02

end Jacobson.Certificate.UniversalVariance.IntegerMixedStates
