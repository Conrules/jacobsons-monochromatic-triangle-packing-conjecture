import Jacobson.UniversalVarianceSmallBlocks.Family002.EntrySound
import Jacobson.UniversalVarianceSmallBlocks.Family002.OneFamily
import Jacobson.UniversalVarianceIntegerTables.Tables

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open IntegerMixedStates
theorem computed_eq (l r : Nat) : computed l r = ActiveIndex.raw NumericalData.group02 [2] entry02 l r := by
  have filtered : (NumericalData.group02.families.filter (fun f => ([2] : List Nat).contains f.2)) = [(oneFamily,2)] := by rfl
  have root : NumericalData.group02.rootMask = 1 := rfl
  rw [← fastEntry_eq,ActiveIndex.raw,filtered,root]
  have atTwo : fastEntry 2 = matrixEntry := by funext i j; rfl
  simp [computed,atTwo]
noncomputable def represents (p : Nat × Nat) := ActiveIndex.cell order02 (IntegerTables.table02.atCodes p.1 p.2) (computed p.1 p.2)

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
