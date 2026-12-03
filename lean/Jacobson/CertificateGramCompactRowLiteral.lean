import Jacobson.CertificateGramColumn

/-! Compact source notation for the rows of a packed Gram witness. The
elaborated rows are ordinary `WideRankVector` literals. The certificate checks
their decoding against the original rows and verifies the Gram arithmetic. -/
namespace Jacobson.Certificate.PackedGram

open Lean Elab Term Meta

private def rowLiteral (width : Nat) (text : String) : Option Expr := do
  let [weight, entries] := text.splitOn ":" | none
  let multiplier ← weight.toNat?
  let vector ← (entries.splitOn ",").mapM String.toInt?
  let (positive, negative) := vector.foldr (fun x (p, n) =>
    (x.toNat + (p <<< width), (-x).toNat + (n <<< width))) (0, 0)
  return mkApp3 (mkConst ``WideRankVector.mk) (mkNatLit multiplier)
    (mkNatLit positive) (mkNatLit negative)

elab "gramRows%" width:num payload:str : term => do
  let some bits := width.raw.isNatLit? | throwErrorAt width "expected a lane width"
  let some rows := (payload.getString.splitOn ";").mapM (rowLiteral bits) |
    throwErrorAt payload "invalid packed Gram row literal"
  mkListLit (mkConst ``WideRankVector) rows

end Jacobson.Certificate.PackedGram
