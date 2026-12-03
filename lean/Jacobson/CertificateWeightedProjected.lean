import Jacobson.CertificateLocal
import Jacobson.CertificateProjectedData

namespace Jacobson.Certificate.ProjectedWeights

open Projected Orbits Local

structure Assignment where
  host : Nat
  multiplier : Nat

def rows := Projected.Stationarity.rows

def checkRow (catalog : Array String) (entry : Row × Assignment) : Bool :=
  (catalog[entry.2.host]? == some entry.1.graph) && 0 < entry.2.multiplier

def check (catalog : Array String) (assignments : List Assignment) : Bool :=
  (rows.length == assignments.length) && (rows.zip assignments).all (checkRow catalog)

def polynomial (entry : Row × Assignment) : SparsePolynomial :=
  scalePolynomial entry.2.multiplier entry.1.polynomial

theorem row_nonpositive (assignments : List Assignment) (entry : Row × Assignment)
    (occurs : entry ∈ rows.zip assignments) (weight : Nat → Real)
    (feasible : Feasible entry.1.graph weight) :
    polynomialValue weight (polynomial entry) ≤ 0 := by
  have hr := (List.of_mem_zip occurs).1
  have hn := Projected.Stationarity.rows_sound entry.1 hr weight feasible
  rw [polynomial, polynomialValue_scale, Int.cast_natCast]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn

def rowValue (value : MomentFunction) (entry : Row × Assignment) : Real :=
  evaluateHostPolynomial value (graphMask entry.1.graph) (polynomial entry)

def weightedSum (value : MomentFunction) (assignments : List Assignment) : Real :=
  ((rows.zip assignments).map (rowValue value)).sum

theorem weightedSum_nonpositive (value : MomentFunction) (feasible : SupportsFeasible value)
    (assignments : List Assignment) : weightedSum value assignments ≤ 0 := by
  unfold weightedSum
  have hr : ∀ entry ∈ rows.zip assignments, rowValue value entry ≤ 0 := by
    intro entry occurs
    exact feasible entry.1.graph (polynomial entry)
      (fun weight cover => row_nonpositive assignments entry occurs weight cover)
  generalize rows.zip assignments = entries at hr ⊢
  induction entries with
  | nil => exact le_rfl
  | cons hd tl ih =>
    exact add_nonpos (hr hd List.mem_cons_self) (ih fun e he => hr e (List.mem_cons_of_mem _ he))

end Jacobson.Certificate.ProjectedWeights
