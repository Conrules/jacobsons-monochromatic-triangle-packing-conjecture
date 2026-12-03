import Jacobson.UniversalVarianceSmallBlocks.Family002.GroundCell
import Jacobson.CertificateActiveIndexSound

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
theorem represents_value {l r : Nat} (verified : represents (l,r) = true) (w : Nat → ℝ) :
    polynomialValue w (IntegerTables.table02.atCodes l r) = polynomialValue w (NumericalData.group02.atCodes entry02 l r) := by
  change ActiveIndex.cell order02 (IntegerTables.table02.atCodes l r) (computed l r) = true at verified
  rw [computed_eq] at verified
  refine ActiveIndex.cell_value (ids := [2]) (order := order02) ?_ (by decide +kernel) verified w
  intro i hi off
  simp only [NumericalData.group02,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> first | rfl | contradiction
#print axioms represents_value

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
