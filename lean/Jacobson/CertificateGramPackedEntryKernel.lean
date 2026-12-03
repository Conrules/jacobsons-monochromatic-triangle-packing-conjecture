import Lean

/-! The numerical verifier reads a single coefficient of a packed
column tile using only kernel integer arithmetic. -/
namespace Jacobson.Certificate.PackedGram

structure NumericGramTile where
  columns : Nat
  positive : Nat
  negative : Nat

def NumericGramTile.digit (tile : NumericGramTile) (width index : Nat) : Int :=
  let read (bits : Nat) := (bits >>> (width * index)) &&& (2 ^ width - 1)
  (read tile.positive : Int) - read tile.negative

def packedTileDigit (width height : Nat) : List NumericGramTile → Nat → Int
  | [], _ => 0
  | tile :: tail, index =>
    let count := height * tile.columns
    if index < count then tile.digit width index
    else packedTileDigit width height tail (index - count)

end Jacobson.Certificate.PackedGram
