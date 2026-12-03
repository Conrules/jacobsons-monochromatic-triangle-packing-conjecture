import Jacobson.CertificateAssembly

namespace Jacobson.Certificate.Stationarity.Columns

open Orbits Local

abbrev Row := Nat × List RawHost

def column (i : Nat) (rows : List Row) : List RawHost :=
  rows.map fun row => row.2[i]?.getD default

def sumValues (rows : List RawHost) (value : MomentFunction) : ℝ :=
  (rows.map fun row => row.rawValue value).sum

theorem sumValues_append (a b : List RawHost) (value : MomentFunction) :
    sumValues (a ++ b) value = sumValues a value + sumValues b value := by
  simp only [sumValues, List.map_append, List.sum_append]

private theorem seven_elements (parts : List RawHost) (h : parts.length = 7) :
    parts =
      [parts[0]?.getD default, parts[1]?.getD default, parts[2]?.getD default,
        parts[3]?.getD default, parts[4]?.getD default, parts[5]?.getD default,
        parts[6]?.getD default] := by
  rcases parts with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨tooMany, rest⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp_all <;> omega

private theorem two_elements (parts : List RawHost) (h : parts.length = 2) :
    parts = [parts[0]?.getD default, parts[1]?.getD default] := by
  rcases parts with _ | ⟨a, _ | ⟨b, _ | ⟨tooMany, rest⟩⟩⟩ <;> simp_all <;> omega

theorem sum_cols_seven (rows : List Row) (value : MomentFunction)
    (shape : ∀ row ∈ rows, row.2.length = 7) :
    sumValues (rows.flatMap Prod.snd) value =
      sumValues (column 0 rows) value + sumValues (column 1 rows) value +
      sumValues (column 2 rows) value + sumValues (column 3 rows) value +
      sumValues (column 4 rows) value + sumValues (column 5 rows) value +
      sumValues (column 6 rows) value := by
  induction rows with
  | nil => simp [column, sumValues]
  | cons row rest ih =>
      have tail := ih (fun r member => shape r (List.mem_cons_of_mem _ member))
      have head := congrArg (fun ps : List RawHost => sumValues ps value)
        (seven_elements row.2 (shape row List.mem_cons_self))
      simp only [sumValues, column, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
        at head tail
      simp only [List.flatMap_cons, sumValues_append, sumValues, column, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append]
      linarith only [head, tail]

theorem sum_cols_two (rows : List Row) (value : MomentFunction)
    (shape : ∀ row ∈ rows, row.2.length = 2) :
    sumValues (rows.flatMap Prod.snd) value =
      sumValues (column 0 rows) value + sumValues (column 1 rows) value := by
  induction rows with
  | nil => simp [column, sumValues]
  | cons row rest ih =>
      have tail := ih (fun r member => shape r (List.mem_cons_of_mem _ member))
      have head := congrArg (fun ps : List RawHost => sumValues ps value)
        (two_elements row.2 (shape row List.mem_cons_self))
      simp only [sumValues, column, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
        at head tail
      simp only [List.flatMap_cons, sumValues_append, sumValues, column, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append]
      linarith only [head, tail]

end Jacobson.Certificate.Stationarity.Columns
