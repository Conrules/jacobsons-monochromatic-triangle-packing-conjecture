import Jacobson.UniversalVarianceSmallBlocks.Family002.Data
import Jacobson.CertificateUniversalVarianceCandidateFastGram.Family002.Data

namespace Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
open RootNumerics
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open PackedGram.SmallBlock
private theorem exact0 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile0 short0 = true := by decide +kernel
private theorem exact8 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile8 short8 = true := by decide +kernel
private theorem exact16 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile16 short16 = true := by decide +kernel
private theorem exact24 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile24 short24 = true := by decide +kernel
private theorem exact32 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile32 short32 = true := by decide +kernel
private theorem exact40 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile40 short40 = true := by decide +kernel
private theorem exact48 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile48 short48 = true := by decide +kernel
private theorem exact56 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile56 short56 = true := by decide +kernel
private theorem exact64 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile64 short64 = true := by decide +kernel
private theorem exact72 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile72 short72 = true := by decide +kernel
private theorem exact80 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile80 short80 = true := by decide +kernel
private theorem exact88 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile88 short88 = true := by decide +kernel
private theorem exact96 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile96 short96 = true := by decide +kernel
private theorem exact104 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile104 short104 = true := by decide +kernel
private theorem exact112 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile112 short112 = true := by decide +kernel
private theorem exact120 : check 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tile120 short120 = true := by decide +kernel
private theorem all_tiles :
    ValidTiles 55 124 Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.tiles smallTiles := by
  apply ValidTiles.cons exact0
  apply ValidTiles.cons exact8
  apply ValidTiles.cons exact16
  apply ValidTiles.cons exact24
  apply ValidTiles.cons exact32
  apply ValidTiles.cons exact40
  apply ValidTiles.cons exact48
  apply ValidTiles.cons exact56
  apply ValidTiles.cons exact64
  apply ValidTiles.cons exact72
  apply ValidTiles.cons exact80
  apply ValidTiles.cons exact88
  apply ValidTiles.cons exact96
  apply ValidTiles.cons exact104
  apply ValidTiles.cons exact112
  apply ValidTiles.cons exact120
  exact ValidTiles.nil
theorem matrixEntry_eq (i j : Nat) : matrixEntry i j = Jacobson.Certificate.UniversalVariance.CandidateFastGram.Family002.entry i j :=
  entry_eq 55 124 all_tiles _
#print axioms matrixEntry_eq

end Jacobson.Certificate.UniversalVariance.SmallBlocks.Family002
