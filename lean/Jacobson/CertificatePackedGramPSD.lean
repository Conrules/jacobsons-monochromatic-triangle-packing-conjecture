import Jacobson.CertificatePackedGram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

namespace Jacobson.Certificate.PackedGram

open scoped BigOperators

private theorem outer_entry (left right : List Int) (i j : Nat)
    (hi : i < left.length) (hj : j < right.length) :
    (outer left right)[left.length * j + i]? =
      some (right[j]?.getD 0 * left[i]?.getD 0) := by
  induction right generalizing j with
  | nil => simp at hj
  | cons hd tail ih =>
    change (left.map (hd * ·) ++ outer left tail)[left.length * j + i]? = _
    cases j with
    | zero =>
      have hm : i < (left.map (hd * ·)).length := by simpa using hi
      simp [List.getElem?_append_left hm, List.getElem?_map, List.getElem?_eq_getElem hi]
    | succ j =>
      have ht : j < tail.length := by simpa using hj
      rw [List.getElem?_append_right]
      · rw [List.length_map]
        have hsub : left.length * (j + 1) + i - left.length = left.length * j + i := by
          rw [Nat.mul_succ]
          omega
        rw [hsub, ih j ht]
        simp only [List.getElem?_cons_succ]
      · simp only [List.length_map, Nat.mul_succ]
        omega

def RankTerm.entry (row : RankTerm) (i j : Nat) : Int :=
  row.multiplier * (row.right[j]?.getD 0 * row.left[i]?.getD 0)

theorem RankTerm.coefficients_entry (row : RankTerm) (height width i j : Nat)
    (shape : row.shape height width = true) (hi : i < height) (hj : j < width) :
    row.coefficients[height * j + i]? = some (row.entry i j) := by
  have ⟨left, right⟩ := Bool.and_eq_true_iff.mp shape
  have hLeft : row.left.length = height := beq_iff_eq.mp left
  have hRight : row.right.length = width := beq_iff_eq.mp right
  simp only [RankTerm.coefficients, List.getElem?_map, ← hLeft, RankTerm.entry]
  rw [outer_entry]
  · rfl
  · simpa only [hLeft] using hi
  · simpa only [hRight] using hj

private theorem block_index_lt {height width i j : Nat} (hi : i < height) (hj : j < width) :
    height * j + i < height * width := by
  calc
    height * j + i < height * j + height := Nat.add_lt_add_left hi _
    _ = height * (j + 1) := (Nat.mul_succ _ _).symm
    _ ≤ height * width := Nat.mul_le_mul_left _ hj

theorem sumCoefficients_entry (height width i j : Nat) (rows : List RankTerm)
    (shape : ∀ row ∈ rows, row.shape height width = true)
    (hi : i < height) (hj : j < width) :
    (sumCoefficients (height * width) rows)[height * j + i]? =
      some ((rows.map fun row => row.entry i j).sum) := by
  induction rows with
  | nil =>
    simp [sumCoefficients, block_index_lt hi hj]
  | cons hd tail ih =>
    have hdt := hd.coefficients_entry height width i j (shape hd List.mem_cons_self) hi hj
    have htt := ih (fun row hr => shape row (List.mem_cons_of_mem _ hr))
    simp [sumCoefficients, List.getElem?_zipWith, hdt, htt]

noncomputable def matrixValue (n : Nat) (coefficients : List Int) (vector : Fin n → Real) : Real :=
  ∑ j : Fin n, ∑ i : Fin n, (coefficients[n * j.val + i.val]?.getD 0 : Real) * vector i * vector j

noncomputable def dot (n : Nat) (values : List Int) (vector : Fin n → Real) : Real :=
  ∑ i : Fin n, (values[i.val]?.getD 0 : Real) * vector i

theorem int_matrix_value_rank (n : Nat) (row : RankVector)
    (vector : Fin n → Real) :
    (∑ j : Fin n, ∑ i : Fin n,
      ((row.multiplier : Int) * (row.vector[j.val]?.getD 0 * row.vector[i.val]?.getD 0) : Int) *
        vector i * vector j) =
      (row.multiplier : Real) * (dot n row.vector vector) ^ 2 := by
  simp only [dot, Int.cast_mul, Int.cast_natCast, pow_two, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem full_slice (n : Nat) (row : RankVector) (hl : row.vector.length = n) :
    (row.slice 0 n).right = row.vector := by
  simp [RankVector.slice, ← hl]

theorem full_matrix_nonnegative (n : Nat) (rows : List RankVector) (claimed : List Int)
    (shape : ∀ row ∈ rows, row.vector.length = n)
    (exactMatrix : sumCoefficients (n * n) (rows.map (RankVector.slice 0 n)) = claimed)
    (vector : Fin n → Real) : 0 ≤ matrixValue n claimed vector := by
  rw [← exactMatrix]
  clear exactMatrix claimed
  induction rows with
  | nil =>
    simp [matrixValue, sumCoefficients,
      block_index_lt (Fin.isLt _) (Fin.isLt _)]
  | cons head tail ih =>
    have hHead : head.vector.length = n := shape head List.mem_cons_self
    have hTail : ∀ row ∈ tail, row.vector.length = n := fun row hr =>
      shape row (List.mem_cons_of_mem _ hr)
    have hRankShapes :
        ∀ r ∈ (head :: tail).map (RankVector.slice 0 n), r.shape n n = true := by
      intro r hr
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
      have len := shape row hrow
      simp [RankTerm.shape, RankVector.slice, ← len]
    have hTailShapes :
        ∀ r ∈ tail.map (RankVector.slice 0 n), r.shape n n = true := by
      intro r hr
      exact hRankShapes r (List.mem_cons_of_mem _ hr)
    have expansion :
        matrixValue n (sumCoefficients (n * n) ((head :: tail).map (RankVector.slice 0 n))) vector =
          (head.multiplier : Real) * (dot n head.vector vector) ^ 2 +
            matrixValue n (sumCoefficients (n * n) (tail.map (RankVector.slice 0 n))) vector := by
      conv_rhs => rw [← int_matrix_value_rank]
      simp only [matrixValue, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [sumCoefficients_entry n n i.val j.val _ hRankShapes i.isLt j.isLt,
        sumCoefficients_entry n n i.val j.val _ hTailShapes i.isLt j.isLt]
      simp only [Option.getD_some, List.map_cons, List.sum_cons, Int.cast_add, RankTerm.entry,
        full_slice n head hHead]
      simp only [RankVector.slice]
      ring
    rw [expansion]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (ih hTail)

end Jacobson.Certificate.PackedGram
