import Jacobson.CertificateGramPackedEntryKernel
import Jacobson.CertificateGramSliceLookup

namespace Jacobson.Certificate.PackedGram

def NumericGramTile.rankData (tile : NumericGramTile) : WideRankVector :=
  ⟨0, tile.positive, tile.negative⟩

def NumericGramTile.slice (tile : NumericGramTile) : Nat × WideRankVector :=
  (tile.columns, tile.rankData)

theorem packedTileDigit_eq (width height : Nat) (tiles : List NumericGramTile) (index : Nat) :
    packedTileDigit width height tiles index =
      SliceTable.getBitDigit width height (tiles.map NumericGramTile.slice) index := by
  induction tiles generalizing index with
  | nil => rfl
  | cons tile tail ih =>
    simp only [packedTileDigit, List.map_cons, SliceTable.getBitDigit, NumericGramTile.slice]
    rw [ih] <;> rfl

#print axioms packedTileDigit_eq

end Jacobson.Certificate.PackedGram
