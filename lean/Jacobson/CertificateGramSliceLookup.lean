import Jacobson.CertificateGramBitSlices

namespace Jacobson.Certificate.PackedGram

abbrev SliceTable := List (Nat × WideRankVector)

def SliceTable.coefficients (base height : Nat) (blocks : SliceTable) : List Int :=
  blocks.flatMap fun (columns, data) => (data.decode base (height * columns)).vector

def SliceTable.getDigit (base height : Nat) : SliceTable → Nat → Int
  | [], _ => 0
  | (columns, data)::rest, index =>
    if index < height * columns then data.coefficient base index
    else getDigit base height rest (index - height * columns)

theorem SliceTable.getDigit_eq (base height : Nat) (blocks : SliceTable) (index : Nat) :
    (blocks.coefficients base height)[index]?.getD 0 = blocks.getDigit base height index := by
  induction blocks generalizing index with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨columns,data⟩ := head
    change (((data.decode base (height*columns)).vector ++ SliceTable.coefficients base height tail)[index]?).getD 0 = _
    rw [SliceTable.getDigit]
    by_cases hi : index < height*columns
    · have bound : index < (data.decode base (height*columns)).vector.length := by simpa using hi
      rw [if_pos hi, List.getElem?_append_left bound]
      exact data.coefficient_eq _ _ _ hi
    · have hlen : (data.decode base (height*columns)).vector.length ≤ index := by
        simpa using Nat.le_of_not_gt hi
      rw [if_neg hi, List.getElem?_append_right hlen, data.length_decode, ih]

def SliceTable.getBitDigit (width height : Nat) : SliceTable → Nat → Int
  | [], _ => 0
  | (columns, data)::rest, index =>
    if index < height * columns then data.bitCoefficient width index
    else getBitDigit width height rest (index - height * columns)

theorem SliceTable.getBitDigit_eq (width height : Nat) (blocks : SliceTable) (index : Nat) :
    SliceTable.getBitDigit width height blocks index =
      SliceTable.getDigit (2 ^ width) height blocks index := by
  induction blocks generalizing index with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨columns, data⟩ := head
    simp only [SliceTable.getBitDigit, SliceTable.getDigit, WideRankVector.bitCoefficient_eq, ih]

end Jacobson.Certificate.PackedGram
