import Jacobson.CertificatePackedGramPSD

namespace Jacobson.Certificate.PackedGram

/-- The integer vector from a rooted rank-one cut, with the dimension
checked by its type. -/
structure SizedRankVector (dimension : Nat) where
  multiplier : Nat
  entries : Vector Int dimension

def SizedRankVector.toRankVector (row : SizedRankVector dimension) : RankVector :=
  ⟨row.multiplier, row.entries.toList⟩

theorem sizedRows_length (rows : List (SizedRankVector dimension)) (row : RankVector)
    (present : row ∈ rows.map SizedRankVector.toRankVector) :
    row.vector.length = dimension := by
  obtain ⟨original, _, rfl⟩ := List.mem_map.mp present
  exact Vector.length_toList

/-- A vector with a signed zigzag code using 21 bits per coefficient.
The dimension is an argument of the decoder, so dimensions are exact even
when some leading coefficients of a row are zero. -/
structure EncodedRankVector where
  multiplier : Nat
  packed : Nat

def EncodedRankVector.entry (row : EncodedRankVector) (index : Nat) : Int :=
  let digit := (row.packed >>> (21 * index)) % 2097152
  if digit % 2 = 0 then Int.ofNat (digit / 2) else -Int.ofNat ((digit + 1) / 2)

def EncodedRankVector.decode (dimension : Nat) (row : EncodedRankVector) : RankVector :=
  ⟨row.multiplier, List.ofFn (fun i : Fin dimension => row.entry i.val)⟩

theorem encodedRows_length (dimension : Nat) (rows : List EncodedRankVector) (row : RankVector)
    (present : row ∈ rows.map (EncodedRankVector.decode dimension)) :
    row.vector.length = dimension := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp present
  exact List.length_ofFn

end Jacobson.Certificate.PackedGram
