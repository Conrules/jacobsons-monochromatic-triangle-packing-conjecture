import Jacobson.UniversalVarianceSmallBlocks.Family002.Data

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def fastEntry (g i j : Nat) : Int := if g=2 then matrixEntry i j else 0

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
