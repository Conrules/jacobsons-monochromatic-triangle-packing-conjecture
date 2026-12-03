import Jacobson.CertificateGramBitSlices

/-! Computing one packed column at a time avoids forming a multi-column
integer product for each rank row. The resulting packed sum is identical to
the existing slice checker. -/
namespace Jacobson.Certificate.PackedGram.WideRankVector

def bitColumnPacked (width dimension column : Nat) (row : WideRankVector) : Int :=
  (row.multiplier : Int) * row.bitLeftPacked width dimension * row.bitCoefficient width column

def bitColumnSum (width dimension column : Nat) (rows : List WideRankVector) : Int :=
  (rows.map (bitColumnPacked width dimension column)).sum

def bitColumnsPacked (width dimension : Nat) (rows : List WideRankVector) (offset : Nat) : Nat → Int
  | 0 => 0
  | count + 1 => bitColumnSum width dimension offset rows +
      ((bitColumnsPacked width dimension rows (offset + 1) count) <<< (width * dimension))

private theorem bitSlicePacked_succ (width dimension offset count : Nat) (row : WideRankVector) :
    bitSlicePacked width dimension offset (count + 1) row =
      bitColumnPacked width dimension offset row +
        (bitSlicePacked width dimension (offset + 1) count row <<< (width * dimension)) := by
  simp only [bitSlicePacked, bitColumnPacked, spread, Int.shiftLeft_eq]
  ring

private theorem bitSliceSum_succ (width dimension offset count : Nat) (rows : List WideRankVector) :
    bitSliceSum width dimension offset (count + 1) rows =
      bitColumnSum width dimension offset rows +
        (bitSliceSum width dimension (offset + 1) count rows <<< (width * dimension)) := by
  unfold bitSliceSum bitColumnSum
  induction rows with
  | nil => simp [Int.shiftLeft_eq]
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [bitSlicePacked_succ width dimension offset count row, ih]
    simp only [Int.shiftLeft_eq]
    ring

theorem bitColumnsPacked_eq (width dimension : Nat) (rows : List WideRankVector) (offset count : Nat) :
    bitColumnsPacked width dimension rows offset count = bitSliceSum width dimension offset count rows := by
  induction count generalizing offset with
  | zero =>
    simp only [bitColumnsPacked, bitSliceSum, bitSlicePacked, spread, mul_zero]
    induction rows with
    | nil => rfl
    | cons _ _ ih => simpa only [List.map_cons, List.sum_cons, zero_add] using ih
  | succ count ih => rw [bitColumnsPacked, bitSliceSum_succ, ih]

#print axioms bitColumnsPacked_eq

end Jacobson.Certificate.PackedGram.WideRankVector
