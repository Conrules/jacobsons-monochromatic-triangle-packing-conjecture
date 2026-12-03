import Jacobson.UniversalVarianceSmallBlocks.Family002.Data00
import Jacobson.UniversalVarianceSmallBlocks.Family002.Data01
import Jacobson.UniversalVarianceSmallBlocks.Family002.Data02
import Jacobson.UniversalVarianceSmallBlocks.Family002.Data03

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open PackedGram.SmallBlock
noncomputable def smallTiles : List Tile := [short0,short8,short16,short24,short32,short40,short48,short56,short64,short72,short80,short88,short96,short104,short112,short120]
noncomputable def matrixEntry (i j : Nat) : Int := entry 55 124 smallTiles (124*j+i)

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
