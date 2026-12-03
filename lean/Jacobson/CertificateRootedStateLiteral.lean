import Jacobson.CertificateRootedStateTable

/-! Elaborate a serialized state witness directly to the ordinary array
literal. The window comparison checks the resulting polynomials. -/

namespace Jacobson.Certificate.RootNumerics

open Lean

private def parseTerm (text : String) : Option (List Nat × Int) := do
  let [index,coefficient] := text.splitOn ":" | none
  let i ← index.toNat?
  let c ← coefficient.toInt?
  if i = 0 then return ([],c)
  if i < 16 then return ([i-1],c)
  if i < 241 then return ([(i-16)/15,(i-16)%15],c)
  none

private def parsePolynomial (text : String) : Option Polynomial :=
  if text.isEmpty then some [] else (text.splitOn ",").mapM parseTerm

private def parseRow (text : String) : Option (Array Polynomial) := do
  return (← (text.splitOn "|").mapM parsePolynomial).toArray

elab "rootedStateGrid%" payload:str : term => do
  let some rows := (payload.getString.splitOn ";").mapM parseRow
    | throwErrorAt payload "invalid rooted state-grid witness"
  return toExpr rows.toArray

elab "rootedPolynomial%" payload:str : term => do
  let some polynomial := parsePolynomial payload.getString
    | throwErrorAt payload "invalid rooted polynomial witness"
  return toExpr polynomial

elab "integerCoefficients%" payload:str : term => do
  let text := payload.getString
  if text.isEmpty then
    return toExpr ([] : List Int)
  let some coefficients := (text.splitOn ",").mapM String.toInt?
    | throwErrorAt payload "invalid integer coefficient list"
  return toExpr coefficients


end Jacobson.Certificate.RootNumerics


