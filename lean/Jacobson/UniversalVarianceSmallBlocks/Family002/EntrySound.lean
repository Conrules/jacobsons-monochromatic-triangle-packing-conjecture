import Jacobson.UniversalVarianceSmallBlocks.Family002.Entry
import Jacobson.UniversalVarianceSmallBlocks.Family002.Sound
import Jacobson.UniversalVarianceIntegerMixedStates.Entry02

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

theorem fastEntry_eq : fastEntry = IntegerMixedStates.entry02 := by
  funext g i j
  by_cases h : g = 2
  · subst g
    exact matrixEntry_eq i j
  · simp [fastEntry,IntegerMixedStates.entry02,h] <;> split <;> simp_all
#print axioms fastEntry_eq

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
