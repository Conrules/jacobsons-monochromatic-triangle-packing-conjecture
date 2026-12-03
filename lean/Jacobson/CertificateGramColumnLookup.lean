import Jacobson.CertificateGramBitWindow
import Jacobson.CertificateGramSliceLookup

namespace Jacobson.Certificate.PackedGram

deriving instance DecidableEq for WideRankVector

def SliceTable.splitColumns (width height : Nat) (table : SliceTable) : List WideRankVector :=
  table.flatMap fun (columns, data) =>
    List.ofFn fun j : Fin columns => data.bitWindow width (height * j.val) height

theorem SliceTable.getBitDigit_splitColumns (width height : Nat) (table : SliceTable)
    (i j : Nat) (hi : i < height) :
    table.getBitDigit width height (height * j + i) =
      ((table.splitColumns width height)[j]?.map (fun column => column.bitCoefficient width i)).getD 0 := by
  induction table generalizing j with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨columns, data⟩ := head
    simp only [SliceTable.getBitDigit, SliceTable.splitColumns, List.flatMap_cons]
    by_cases hj : j < columns
    · have hnext : height * (j+1) ≤ height * columns :=
        Nat.mul_le_mul_left height (by omega)
      have hindex : height * j + i < height * columns := by
        rw [Nat.mul_succ] at hnext
        omega
      have hlength : j < (List.ofFn fun p : Fin columns =>
          data.bitWindow width (height * p.val) height).length := by
        simpa only [List.length_ofFn] using hj
      rw [if_pos hindex, List.getElem?_append_left hlength, List.getElem?_eq_getElem hlength,
        List.getElem_ofFn, Option.map_some, Option.getD_some]
      exact (data.bitCoefficient_window width (height * j) height i hi).symm
    · have hj' : columns ≤ j := Nat.le_of_not_gt hj
      have hlength : (List.ofFn fun p : Fin columns =>
          data.bitWindow width (height * p.val) height).length ≤ j := by
        simpa only [List.length_ofFn] using hj'
      have hindex : ¬ height * j + i < height * columns := by
        have hle := Nat.mul_le_mul_left height hj'
        omega
      have hshift : height * j + i - height * columns = height * (j-columns) + i := by
        have heq : height * j = height * (j-columns) + height * columns := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hj']
        omega
      rw [if_neg hindex, hshift, List.getElem?_append_right hlength, List.length_ofFn]
      exact ih (j-columns)

/-- Column-sized literals support direct matrix lookup and small parser inputs. -/
structure WideGramColumns where
  width : Nat
  height : Nat
  columns : Array WideRankVector
  deriving Inhabited

def WideGramColumns.entry (data : WideGramColumns) (i j : Nat) : Int :=
  (data.columns[j]?.map (fun column => column.bitCoefficient data.width i)).getD 0

theorem WideGramColumns.entry_eq_of_columns (data : WideGramColumns)
    (table : SliceTable) (h : data.columns.toList = table.splitColumns data.width data.height)
    (i j : Nat) (hi : i < data.height) :
    data.entry i j = table.getBitDigit data.width data.height (data.height * j + i) := by
  rw [WideGramColumns.entry, ← Array.getElem?_toList, h,
    SliceTable.getBitDigit_splitColumns _ _ _ _ _ hi]

end Jacobson.Certificate.PackedGram
