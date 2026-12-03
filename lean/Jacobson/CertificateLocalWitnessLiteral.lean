import Lean

/-! Compact surface syntax for the same typed local witness lists. The
existing coefficient equalities still check every generated witness. -/
namespace Jacobson.Certificate.Local

open Lean

private def parseList (parse : String → Option α) (text : String) : Option (List α) :=
  if text.isEmpty then some [] else (text.splitOn ",").mapM parse

private def parseEntries (parse : String → Option α) (text : String) :
    Option (List (List Nat × α)) :=
  if text.isEmpty then some [] else
    (text.splitOn ";").mapM fun entry => do
      let [indices, weight] := entry.splitOn ":" | none
      return (← parseList String.toNat? indices, ← parse weight)

elab "localFacetProducts%" payload:str : term => do
  let some values := parseEntries String.toNat? payload.getString
    | throwErrorAt payload "invalid local nonnegative product witness"
  return toExpr values

elab "localSparsePolynomial%" payload:str : term => do
  let some values := parseEntries String.toInt? payload.getString
    | throwErrorAt payload "invalid local sparse polynomial"
  return toExpr values

elab "localIntVector%" payload:str : term => do
  let some values := parseList String.toInt? payload.getString
    | throwErrorAt payload "invalid local integer vector"
  return toExpr values

end Jacobson.Certificate.Local
