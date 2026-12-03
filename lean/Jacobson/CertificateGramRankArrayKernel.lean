import Lean

namespace Jacobson.Certificate.PackedGram

structure RankArray where
  multiplier : Nat
  values : Array Int

def RankArray.entry (r : RankArray) (i j : Nat) : Int :=
  (r.multiplier : Int) * (r.values[j]?.getD 0 * r.values[i]?.getD 0)

def rankArrayEntry (rows : List RankArray) (i j : Nat) : Int :=
  (rows.map fun row => row.entry i j).sum

end Jacobson.Certificate.PackedGram
