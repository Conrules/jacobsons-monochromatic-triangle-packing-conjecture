import Jacobson.CertificateGramPackedEntrySemantics
import Jacobson.CertificatePackedGramPSD

/-! Assemble checked adjacent column tiles by a single generic induction. -/
namespace Jacobson.Certificate.PackedGram

inductive CheckedTiles (base dimension : Nat) (rows : List WideRankVector) :
    Nat → Nat → SliceTable → Prop where
  | nil (offset : Nat) : CheckedTiles base dimension rows offset 0 []
  | cons {offset width count : Nat} {head : WideRankVector} {tail : SliceTable}
      (tile : sumCoefficients (dimension * width)
        (rows.map fun row => (row.decode base dimension).slice offset width) =
        (head.decode base (dimension * width)).vector)
      (rest : CheckedTiles base dimension rows (offset + width) count tail) :
      CheckedTiles base dimension rows offset (width + count) ((width, head) :: tail)

private theorem decoded_shape (base dimension : Nat) (raw : List WideRankVector) :
    ∀ row ∈ raw.map (WideRankVector.decode base dimension), row.vector.length = dimension := by
  intro row belongs
  obtain ⟨data, _, rfl⟩ := List.mem_map.mp belongs
  exact data.length_decode base dimension

theorem CheckedTiles.coefficients {base dimension offset count : Nat}
    {raw : List WideRankVector} {table : SliceTable}
    (accepted : CheckedTiles base dimension raw offset count table)
    (fit : offset + count ≤ dimension) :
    sumCoefficients (dimension * count)
      ((raw.map (WideRankVector.decode base dimension)).map (RankVector.slice offset count)) =
      table.coefficients base dimension := by
  revert fit
  let rows := raw.map (WideRankVector.decode base dimension)
  have shape : ∀ row ∈ rows, row.vector.length = dimension := decoded_shape base dimension raw
  induction accepted with
  | nil offset =>
    intro bounded
    change sumCoefficients (dimension * 0) (rows.map (RankVector.slice offset 0)) = []
    apply List.length_eq_zero_iff.mp
    apply (sumCoefficients_length _ _ ?_).trans (Nat.mul_zero _)
    intro term present
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp present
    simp [RankTerm.coefficients, RankVector.slice, outer]
  | @cons offset width count head tail tile rest ih =>
    intro bounded
    change sumCoefficients (dimension * (width + count))
      (rows.map (RankVector.slice offset (width + count))) =
      (head.decode base (dimension * width)).vector ++ tail.coefficients base dimension
    have hHead : sumCoefficients (dimension * width) (rows.map (RankVector.slice offset width)) =
        (head.decode base (dimension * width)).vector := by
      simpa only [rows, List.map_map, Function.comp_def] using tile
    rw [rankSlices_append rows dimension offset width count shape (by omega), hHead, ih (by omega)]

theorem CheckedTiles.nonnegative {base dimension : Nat} {raw : List WideRankVector}
    {table : SliceTable} (accepted : CheckedTiles base dimension raw 0 dimension table)
    (v : Fin dimension → ℝ) : 0 ≤ matrixValue dimension (table.coefficients base dimension) v :=
  full_matrix_nonnegative dimension (raw.map (WideRankVector.decode base dimension))
    (table.coefficients base dimension) (decoded_shape base dimension raw)
    (accepted.coefficients (by simp)) v

#print axioms CheckedTiles.nonnegative

end Jacobson.Certificate.PackedGram
