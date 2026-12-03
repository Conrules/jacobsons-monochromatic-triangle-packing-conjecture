import Jacobson.CertificateGramPSDReuse
import Jacobson.CertificateGramRankArrayKernel

/-! A short residual can be evaluated from its literal rank vectors. Its
positivity follows from the Gram identity without checking a dense table. -/
namespace Jacobson.Certificate.PackedGram

def RankArray.toRankVector (r : RankArray) : RankVector :=
  ⟨r.multiplier, r.values.toList⟩

theorem rankArrayShape (rows : List RankArray) (dimension : Nat)
    (checked : rows.all (fun row => row.values.size == dimension) = true) :
    ∀ row ∈ rows, row.values.size = dimension :=
  fun row mem => beq_iff_eq.mp (List.all_eq_true.mp checked row mem)

private theorem rankArraySlice_entry (dimension : Nat) (row : RankArray)
    (shape : row.values.size = dimension) (i j : Nat) :
    (row.toRankVector.slice 0 dimension).entry i j = row.entry i j := by
  have length : row.values.toList.length = dimension := by simpa using shape
  have take : row.values.toList.take dimension = row.values.toList :=
    List.take_of_length_le length.le
  simp only [RankVector.slice, RankTerm.entry, RankArray.toRankVector, RankArray.entry,
    List.drop_zero, take, Array.getElem?_toList]

theorem rankArrayEntry_psd (dimension : Nat) (rows : List RankArray)
    (shape : ∀ row ∈ rows, row.values.size = dimension) (v : Fin dimension → ℝ) :
    0 ≤ matrixValue dimension (entryCoefficients dimension (rankArrayEntry rows)) v := by
  let vectors := rows.map RankArray.toRankVector
  have sized (r : RankVector) (mem : r ∈ vectors) : r.vector.length = dimension := by
    obtain ⟨row, present, rfl⟩ := List.mem_map.mp mem
    simpa [RankArray.toRankVector] using shape row present
  have shaped (r : RankTerm) (mem : r ∈ vectors.map (RankVector.slice 0 dimension)) :
      r.shape dimension dimension = true := by
    obtain ⟨row, present, rfl⟩ := List.mem_map.mp mem
    have length := sized row present
    simp [RankVector.slice, RankTerm.shape, ← length]
  let coefficients := sumCoefficients (dimension * dimension) (vectors.map (RankVector.slice 0 dimension))
  have cell (i j : Fin dimension) : coefficients[dimension*j.val+i.val]?.getD 0 =
      rankArrayEntry rows i.val j.val := by
    change (sumCoefficients (dimension * dimension) (vectors.map (RankVector.slice 0 dimension)))[
      dimension * j.val + i.val]?.getD 0 = _
    rw [sumCoefficients_entry dimension dimension i.val j.val _ shaped i.isLt j.isLt, Option.getD_some]
    simp only [vectors, rankArrayEntry, List.map_map, Function.comp_def]
    congr 1
    exact List.map_congr_left fun row mem => rankArraySlice_entry dimension row (shape row mem) i.val j.val
  have same : matrixValue dimension (entryCoefficients dimension (rankArrayEntry rows)) v =
      matrixValue dimension coefficients v := by
    simp_rw [matrixValue, entryCoefficients_get, cell]
  rw [same]
  exact full_matrix_nonnegative dimension vectors coefficients sized rfl v

#print axioms rankArrayEntry_psd

end Jacobson.Certificate.PackedGram
